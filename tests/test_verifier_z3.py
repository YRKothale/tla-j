"""End-to-end tests for Z3 QF-SMT BMC, Proposition 1 Lasso Fairness,
§4.4 Anti-Vacuity Mutation Guard, and Eq. 7 Two-Mode MaxSMT MCS extraction.
"""

from __future__ import annotations

import importlib.util
import json
import unittest
from pathlib import Path

from tlaj import check, parse

HAS_Z3 = importlib.util.find_spec("z3") is not None
ROOT = Path(__file__).resolve().parent.parent


@unittest.skipUnless(HAS_Z3, "z3-solver not installed (run: pip install z3-solver)")
class TestVerifierZ3(unittest.TestCase):
    def test_listing_1_passes_safety_liveness_and_mutation_guard(self) -> None:
        from tlaj.compiler_z3 import verify_spec

        src = (ROOT / "examples" / "payment_protocol.tlaj").read_text(encoding="utf-8")
        report = verify_spec(check(parse(src)), k=5, run_mutation_guard=True)

        self.assertTrue(report.passed, msg=json.dumps(report.to_dict(), indent=2))
        self.assertEqual(report.typeok_result.status, "PROVED")
        self.assertEqual(len(report.property_results), 5)
        for pr in report.property_results:
            self.assertEqual(pr.status, "PROVED", msg=f"Failed property: {pr.property_str}")
        self.assertEqual(report.unreachable_actions, ())
        self.assertTrue(all(m.passed for m in report.mutation_results))

    def test_mutant_m1_refund_caught_with_eq7_mcs_and_itf(self) -> None:
        from tlaj.compiler_z3 import verify_spec

        src = (ROOT / "examples" / "payment_mutant_m1_refund.tlaj").read_text(encoding="utf-8")
        report = verify_spec(check(parse(src)), k=5, run_mutation_guard=False)

        self.assertFalse(report.passed)
        disjoint_res = next(r for r in report.property_results if "intersect" in r.property_str)
        self.assertEqual(disjoint_res.status, "VIOLATED")
        self.assertIsNotNone(disjoint_res.repair_record)
        assert disjoint_res.repair_record is not None

        itf = disjoint_res.repair_record.to_itf_dict()
        self.assertEqual(itf["#meta"]["format"], "ITF")
        self.assertEqual(itf["regime"], "mode2_safety_clamping")
        self.assertGreaterEqual(len(itf["states"]), 4)  # init -> debit -> settle -> refund
        self.assertTrue(
            any(item["action"] == "refund" and "refunded" in item["clause"] for item in itf["minimal_correction_subset"]),
            msg=f"Expected MCS to localize refund update, got: {itf['minimal_correction_subset']}",
        )

    def test_mutant_overdraft_caught_with_eq7_mcs(self) -> None:
        from tlaj.compiler_z3 import verify_spec

        src = (ROOT / "examples" / "payment_mutant_overdraft.tlaj").read_text(encoding="utf-8")
        report = verify_spec(check(parse(src)), k=4, run_mutation_guard=False)

        self.assertFalse(report.passed)
        bal_res = next(r for r in report.property_results if "balance >= 0" in r.property_str)
        self.assertEqual(bal_res.status, "VIOLATED")
        assert bal_res.repair_record is not None
        self.assertTrue(
            any(item.action == "debit" and "balance" in item.clause for item in bal_res.repair_record.mcs)
        )

    def test_mode1_catches_dead_overconstrained_action(self) -> None:
        from tlaj.compiler_z3 import verify_spec

        dead_spec = """\
schema:
  vars:
    x: int[0, 10] = 0
properties:
  - always(x >= 0)
action step():
  require(x >= 0)
  require(x < 0)
  mutates:
    x = x + 1
"""
        report = verify_spec(check(parse(dead_spec)), k=3, run_mutation_guard=True)
        self.assertFalse(report.passed)
        self.assertIn("step", report.unreachable_actions)
        self.assertEqual(len(report.dead_action_records), 1)
        mcs = report.dead_action_records[0].mcs
        self.assertEqual(len(mcs), 1)
        self.assertEqual(mcs[0].kind, "guard")

    def test_mutation_guard_rejects_vacuous_tautology(self) -> None:
        from tlaj.compiler_z3 import verify_spec

        taut_spec = """\
schema:
  vars:
    x: int[0, 5] = 0
properties:
  - always(x >= 0 or x < 0)
action inc():
  require(x < 5)
  mutates:
    x = x + 1
"""
        report = verify_spec(check(parse(taut_spec)), k=3, run_mutation_guard=True)
        self.assertFalse(report.passed)
        self.assertEqual(len(report.mutation_results), 1)
        self.assertFalse(report.mutation_results[0].passed)
        self.assertIn("VACUOUS", report.mutation_results[0].reason)

    def test_liveness_lasso_catches_unfair_starvation(self) -> None:
        from tlaj.compiler_z3 import verify_spec

        unfair_spec = """\
schema:
  vars:
    done: bool = false
properties:
  - always eventually(done == true)
action finish():
  require(done == false)
  mutates:
    done = true
"""
        report = verify_spec(check(parse(unfair_spec)), k=3, run_mutation_guard=False)
        self.assertFalse(report.passed)
        self.assertEqual(report.property_results[0].status, "VIOLATED")
        assert report.property_results[0].repair_record is not None
        self.assertEqual(report.property_results[0].repair_record.regime, "liveness_lasso")

    def test_any_in_nondeterministic_choice(self) -> None:
        from tlaj.compiler_z3 import verify_spec

        nondet = """\
schema:
  domains:
    Mode: enum[a, b, c]
  vars:
    cur: Mode = a
    allowed: set[Mode, 3] = {a, b}
properties:
  - always(cur in allowed)
action pick():
  mutates:
    cur = any_in(allowed)
"""
        report = verify_spec(check(parse(nondet)), k=4, run_mutation_guard=False)
        self.assertTrue(report.passed)

    def test_po_8842_lc_policy_proves_with_mutation_guard(self) -> None:
        from tlaj.compiler_z3 import verify_spec

        src = (ROOT / "examples" / "po_8842_lc.tlaj").read_text(encoding="utf-8")
        report = verify_spec(check(parse(src)), k=4, run_mutation_guard=True)

        self.assertTrue(report.passed, msg=json.dumps(report.to_dict(), indent=2))
        self.assertEqual(report.typeok_result.status, "PROVED")
        self.assertEqual(len(report.property_results), 4)
        self.assertTrue(all(r.status == "PROVED" for r in report.property_results))
        self.assertEqual(report.unreachable_actions, ())
        self.assertTrue(all(m.passed for m in report.mutation_results))


if __name__ == "__main__":
    unittest.main()
