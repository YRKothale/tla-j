# AGENTS.md — Instructions for Coding & Specification Agents

This repository implements **TLA-J v1.0** (`spec/tlaj-v1.ebnf`), a protocol-level vericoding language and Execution Control Layer (ECL) for autonomous agents.

## Mandatory Rules When Authoring or Repairing `.tlaj` Specifications

1. **Specification First, Never Weaken Invariants:**
   * When `python3 -m tlaj verify <file.tlaj>` reports a violation or MCS record, fix the action's `require(...)` guards or `mutates:` updates.
   * **Never** weaken, delete, or tautologize a `properties:` invariant to force verification to pass. The §4.4 anti-vacuity mutation guard will reject tautologies and finite-domain-saturated invariants anyway.
2. **Respect Canonical v1.0 Syntax (`spec/tlaj-v1.ebnf`):**
   * Strictly 2-space indentation; no tabs; no chained comparisons (`0 <= x <= 5` is illegal—use `0 <= x and x <= 5`).
   * Every `int` must carry closed bounds (`int[low, high]`). Every `set` and `list` must declare an explicit finite capacity (`set[Domain, MaxCap]`).
   * Every `vars:` entry must include an inline constant initializer (`= ...`).
   * Never write `UNCHANGED`—the compiler injects frame conditions automatically for every variable absent from `mutates:`.
   * Use ASCII keywords (`and`, `or`, `not`, `=>`, `union`, `intersect`, `subseteq`, `in`, `not_in`), never Unicode math symbols.
3. **Avoid Domain-Vacuous Bounds:**
   * If you declare `always(size(s) <= MaxCap)` over a `set[Domain, MaxCap]`, ensure `|Domain| > MaxCap` so the invariant actively constrains transitions and passes the §4.4 mutation guard.
4. **Always Verify After Edits:**
   ```bash
   python3 -W error -m unittest discover -s tests -v
   python3 -W error -m tlaj verify <your_spec.tlaj> -k 5
   ```
5. **Read the Full Authoring Skill:** See `skills/tlaj-author/SKILL.md` for templates, MCS repair workflows, and anti-patterns.
