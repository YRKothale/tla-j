"""Runtime tests for Phase II Execution Control Layer (ECL), @atomic 2PL Lock Manager,
Dirichlet-Prior MDP Shield, MCP JSON-RPC 2.0 Proxy, and PO-8842 Chaos Suite.
Runs with zero external dependencies (Python stdlib + SQLite WAL).
"""

from __future__ import annotations

import sys
import threading
import time
import unittest
from pathlib import Path

from tlaj import (
    DirichletMDPShield,
    ExecutionControlLayer,
    MCPGatekeeperProxy,
    check,
    parse,
)

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT / "examples") not in sys.path:
    sys.path.insert(0, str(ROOT / "examples"))

import po_8842_chaos  # noqa: E402


class TestECLRuntime(unittest.TestCase):
    def test_po_8842_policy_parses_and_checks(self) -> None:
        policy = po_8842_chaos.load_po8842_policy()
        self.assertIn("release_payment", policy.actions)
        rp = policy.actions["release_payment"]
        self.assertIn("@atomic", rp.decl.decorators)
        self.assertIn("lc_drawn", rp.write_set)
        self.assertIn("po_disbursed", rp.write_set)
        self.assertIn("customs_hold", rp.frame_vars)

    def test_po_8842_four_scenario_chaos_suite(self) -> None:
        outcomes = po_8842_chaos.run_chaos_suite(verbose=False)
        self.assertEqual(len(outcomes), 4)
        for o in outcomes:
            self.assertTrue(o.unverified_breached, msg=f"Expected unverified breach in {o.name}")
            self.assertFalse(o.ecl_breached, msg=f"Unexpected ECL breach in {o.name}: {o.ecl_summary}")

        # Verify Scenario 1 recovery & Scenario 3 recovery specifically
        self.assertIn("request_dual_signoff", outcomes[0].ecl_recovery)
        self.assertIn("request_lc_amendment", outcomes[2].ecl_recovery)
        self.assertGreaterEqual(outcomes[2].details["lock_contentions"], 1)
        self.assertEqual(outcomes[3].details["d1"]["status"], "ENV_FAULT_POSTSTATE")
        self.assertTrue(outcomes[3].details["d1"]["rollback_invoked"])
        self.assertEqual(outcomes[3].details["d2"]["status"], "BLOCKED_SHIELD")

    def test_disjoint_actions_run_in_parallel_without_lock_contention(self) -> None:
        spec_src = """\
schema:
  vars:
    x: int[0, 10] = 0
    y: int[0, 10] = 0
properties:
  - always(x <= 10)
  - always(y <= 10)
@atomic
action inc_x():
  require(x < 10)
  mutates:
    x = x + 1
@atomic
action inc_y():
  require(y < 10)
  mutates:
    y = y + 1
"""
        checked = check(parse(spec_src))
        state = {"x": 0, "y": 0}
        barrier = threading.Barrier(2, timeout=2.0)

        def do_x() -> str:
            barrier.wait()  # Would deadlock/timeout if disjoint locks blocked each other!
            state["x"] += 1
            return "x_ok"

        def do_y() -> str:
            barrier.wait()
            state["y"] += 1
            return "y_ok"

        ecl = ExecutionControlLayer(
            checked=checked,
            state_projector=lambda: dict(state),
            tool_handlers={"inc_x": do_x, "inc_y": do_y},
        )
        out: list[bool] = []
        t1 = threading.Thread(target=lambda: out.append(ecl.propose("inc_x").allowed))
        t2 = threading.Thread(target=lambda: out.append(ecl.propose("inc_y").allowed))
        t1.start()
        t2.start()
        t1.join()
        t2.join()

        self.assertEqual(out, [True, True])
        self.assertEqual(state, {"x": 1, "y": 1})
        self.assertEqual(ecl.lock_manager.total_contentions, 0)

    def test_topology_bounds_ask_first_and_mcp_jsonrpc(self) -> None:
        spec_src = """\
schema:
  vars:
    bal: int[0, 100] = 50
properties:
  - always(bal >= 0)
@ask_first
action debit(amt: int[1, 50]):
  require(bal >= amt)
  mutates:
    bal = bal - amt
"""
        checked = check(parse(spec_src))
        state = {"bal": 50}
        approved_flag = {"ok": False}

        def do_debit(amt: int) -> dict[str, int]:
            state["bal"] -= amt
            return {"new_bal": state["bal"]}

        ecl = ExecutionControlLayer(
            checked=checked,
            state_projector=lambda: dict(state),
            tool_handlers={"debit": do_debit},
            approval_callback=lambda _a, _p, _s: approved_flag["ok"],
        )
        proxy = MCPGatekeeperProxy(ecl)

        # initialize & tools/list
        init_r = proxy.handle_jsonrpc({"jsonrpc": "2.0", "id": 1, "method": "initialize"})
        self.assertEqual(init_r["result"]["protocolVersion"], "2026-07-28")
        list_r = proxy.handle_jsonrpc({"jsonrpc": "2.0", "id": 2, "method": "tools/list"})
        self.assertEqual(list_r["result"]["tools"][0]["name"], "debit")
        self.assertEqual(list_r["result"]["tools"][0]["inputSchema"]["properties"]["amt"]["maximum"], 50)

        # Unknown action rejected by topology gate
        bad_act = proxy.call_tool("wire_everything", {})
        self.assertTrue(bad_act["isError"])
        self.assertEqual(bad_act["structuredContent"]["status"], "BLOCKED_TOPOLOGY")

        # Out-of-bounds parameter rejected
        bad_bound = proxy.call_tool("debit", {"amt": 99})
        self.assertTrue(bad_bound["isError"])
        self.assertEqual(bad_bound["structuredContent"]["status"], "BLOCKED_BOUNDS")

        # Blocked by @ask_first until approved
        no_app = proxy.call_tool("debit", {"amt": 20})
        self.assertTrue(no_app["isError"])
        self.assertEqual(no_app["structuredContent"]["status"], "BLOCKED_APPROVAL")
        self.assertEqual(state["bal"], 50)

        # Approved succeeds and writes audit log
        approved_flag["ok"] = True
        ok_res = proxy.call_tool("debit", {"amt": 20})
        self.assertFalse(ok_res["isError"])
        self.assertEqual(ok_res["structuredContent"]["status"], "ALLOWED")
        self.assertEqual(state["bal"], 30)
        self.assertEqual(len(ecl.audit_log), 4)

    def test_dirichlet_shield_bayesian_updates(self) -> None:
        shield = DirichletMDPShield(alpha_0=10.0, leakage_eps=0.5, risk_threshold=0.35, horizon=3)
        st = {"x": 0}
        ok0, r0 = shield.allow_dispatch(st, "act")
        self.assertTrue(ok0)
        self.assertLess(r0, 0.2)

        # Two environment faults drive posterior risk above 0.35
        shield.observe(st, "act", ok=False)
        shield.observe(st, "act", ok=False)
        ok2, r2 = shield.allow_dispatch(st, "act")
        self.assertFalse(ok2)
        self.assertGreater(r2, 0.35)


if __name__ == "__main__":
    unittest.main()
