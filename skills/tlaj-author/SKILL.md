---
name: tlaj-author
description: Author, verify, and repair bounded TLA-J v1.0 protocol specifications using the tlaj CLI and Two-Mode MaxSMT MCS feedback without weakening safety invariants.
---

# TLA-J v1.0 Protocol Authoring & MCS Repair Skill

## Workflow

1. **Draft the schema with strict finite bounds:**
   * Put numeric limits in `schema.constants`, finite entity identifiers in `schema.domains`, and initialized state in `schema.vars`.
   * Ensure domain sizes strictly exceed any capacity bound checked by a `size(...) <= Cap` invariant (otherwise the invariant holds vacuously across the finite universe).
2. **Express safety and liveness properties:**
   * Prefix each property under `properties:` with `- ` and use `always(...)`, `never(...)`, `eventually(...)`, `eventually always(...)`, or `always eventually(...)`.
   * If declaring a liveness property, decorate at least one progress action with `@fair_weak` or `@fair_strong` (avoids WF-6 warnings and stuttering counterexamples).
3. **Write canonical atomic actions:**
   * Decorate shared-state mutators with `@atomic` (enables 2PL read/write locking in the ECL) and human-gated actions with `@ask_first`.
   * Put all preconditions in `require(...)` lines and list only modified variables under `mutates:` (all reads see pre-state values; omitted variables stay unchanged automatically).
4. **Check and verify with Z3:**
   ```bash
   python3 -m tlaj check path/to/spec.tlaj
   python3 -m tlaj verify path/to/spec.tlaj -k 5 --json
   ```
5. **Repair from MCS + ITF (never weaken invariants):**
   * **Mode 1 (`mode1_overconstrained`):** An action is dead/unreachable. Inspect the `minimal_correction_subset` guard(s) and relax contradictory `require(...)` clauses.
   * **Mode 2 (`mode2_safety_clamping`):** A transition violated an invariant. Read the counterexample trace and the localized `line`/`clause` in `minimal_correction_subset`. Add the missing `require(...)` guard on the implicated action or correct its `mutates:` expression.
   * **Vacuity failure (`Mutation Guard §4.4`):** Either the property is a tautology, its bound is saturated by the domain size, or a guard is redundant. Strengthen the model or domain bounds rather than disabling the guard.
