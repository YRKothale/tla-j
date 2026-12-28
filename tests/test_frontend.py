"""Frontend test suite for TLA-J v1.0 (runs with stdlib unittest or pytest)."""

from __future__ import annotations

import unittest
from pathlib import Path

from tlaj import CheckError, ParseError, check, parse

ROOT = Path(__file__).resolve().parent.parent


class TestFrontend(unittest.TestCase):
    def test_listing_1_parses_and_checks(self) -> None:
        src = (ROOT / "examples" / "payment_protocol.tlaj").read_text(encoding="utf-8")
        checked = check(parse(src))

        self.assertEqual(checked.constants, {"MaxOrders": 3, "MaxBalance": 1000})
        self.assertEqual(checked.domains["Order"], ("o1", "o2", "o3", "o4"))
        self.assertEqual(checked.init_values["balance"], 1000)
        self.assertEqual(checked.init_values["paid"], frozenset())
        self.assertEqual(checked.warnings, ())
        self.assertEqual(checked.total_state_space(), 10_135_125)

        debit = checked.actions["debit"]
        self.assertEqual(debit.read_set, frozenset({"balance", "paid"}))
        self.assertEqual(debit.write_set, frozenset({"balance", "paid", "phase"}))
        self.assertEqual(debit.frame_vars, frozenset({"shipped", "refunded"}))

        settle = checked.actions["settle"]
        self.assertEqual(settle.read_set, frozenset({"paid", "shipped", "refunded"}))
        self.assertEqual(settle.write_set, frozenset({"shipped", "phase"}))
        self.assertEqual(settle.frame_vars, frozenset({"balance", "paid", "refunded"}))

    def test_rejects_unbounded_int(self) -> None:
        bad = """\
schema:
  vars:
    x: int = 0
properties:
  - always(x >= 0)
action inc():
  mutates:
    x = x + 1
"""
        with self.assertRaisesRegex(ParseError, "unbounded 'int'"):
            parse(bad)

    def test_rejects_chained_comparison(self) -> None:
        bad = """\
schema:
  vars:
    x: int[0, 5] = 1
properties:
  - always(0 <= x <= 5)
action noop():
  mutates:
    x = x
"""
        with self.assertRaises(ParseError):
            parse(bad)

    def test_bool_mutation_and_implication_precedence(self) -> None:
        src = """\
schema:
  vars:
    a: bool = false
    b: bool = true
    s: set[enum[k1, k2], 2] = {}
properties:
  - always(a and b => not (k1 in s))
action flip():
  mutates:
    a = (a or b) and not a
    b = any_in({true, false})
"""
        checked = check(parse(src))
        self.assertEqual(checked.actions["flip"].read_set, frozenset({"a", "b"}))

    def test_rejects_empty_any_in_and_emits_wf6_warning(self) -> None:
        no_fair = """\
schema:
  vars:
    x: int[0, 2] = 0
properties:
  - always eventually(x == 2)
action step():
  mutates:
    x = x + 1
"""
        checked = check(parse(no_fair))
        self.assertEqual(len(checked.warnings), 1)
        self.assertIn("WF-6", checked.warnings[0].message)

        empty_any = """\
schema:
  vars:
    x: int[0, 2] = 0
properties:
  - always(x >= 0)
action bad():
  mutates:
    x = any_in({})
"""
        with self.assertRaisesRegex(CheckError, "statically empty"):
            check(parse(empty_any))

    def test_rejects_type_mismatch_and_shadowing(self) -> None:
        bad_shadow = """\
schema:
  constants:
    Max: int = 5
  vars:
    x: int[0, Max] = 0
properties:
  - always(x >= 0)
action step(Max: int[0, 1]):
  mutates:
    x = Max
"""
        with self.assertRaisesRegex(CheckError, "shadows"):
            check(parse(bad_shadow))

        bad_set = """\
schema:
  domains:
    A: enum[a1]
    B: enum[b1]
  vars:
    sa: set[A, 1] = {}
properties:
  - always(b1 in sa)
action noop():
  mutates:
    sa = sa
"""
        with self.assertRaisesRegex(CheckError, "Type mismatch"):
            check(parse(bad_set))


if __name__ == "__main__":
    unittest.main()
