"""Tests for the trusted TLA+ translation kernel (zero external dependencies)."""

from __future__ import annotations

import unittest
from pathlib import Path

from tlaj import check, compile_to_tlaplus, compile_to_tlc_cfg, parse

ROOT = Path(__file__).resolve().parent.parent


class TestTLAPlusCompiler(unittest.TestCase):
    def test_emits_listing_1_tlaplus_and_cfg(self) -> None:
        src = (ROOT / "examples" / "payment_protocol.tlaj").read_text(encoding="utf-8")
        checked = check(parse(src))
        tla = compile_to_tlaplus(checked, module_name="PaymentProtocol")
        cfg = compile_to_tlc_cfg(checked)

        self.assertIn("---- MODULE PaymentProtocol ----", tla)
        self.assertIn('Order == {"o1", "o2", "o3", "o4"}', tla)
        self.assertIn(r"\* @type: Set(Str);", tla)
        self.assertIn(r"(order \notin paid)", tla)
        self.assertIn(r"UNCHANGED <<refunded, shipped>>", tla)
        self.assertIn(r"UNCHANGED <<balance, paid, refunded>>", tla)
        self.assertIn(r"SF_vars((\E order \in Order : settle(order)))", tla)
        self.assertIn(r"WF_vars((\E order \in Order, amount \in (1..1000) : refund(order, amount)))", tla)
        self.assertIn(r"Inv_1 == (shipped \subseteq paid)", tla)
        self.assertIn(r"Live_0 == []<>((paid = (shipped \cup refunded)))", tla)
        self.assertTrue(tla.strip().endswith("===="))

        self.assertIn("SPECIFICATION Spec", cfg)
        self.assertIn("INVARIANT TypeOK", cfg)
        self.assertIn("INVARIANT Inv_0", cfg)
        self.assertIn("PROPERTY Live_0", cfg)


if __name__ == "__main__":
    unittest.main()
