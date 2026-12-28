# Threat Model & Scope Boundaries

> **Research Preview Notice:** TLA-J `v0.1.0` is an unaudited research and reference implementation. **Do not deploy it in front of live financial funds, production infrastructure, or safety-critical systems without independent auditing and transactional downstream safeguards.**

Formal methods gain trust by stating their assumptions plainly. This document defines what TLA-J proves, what it trusts, and which failure classes remain outside its guarantee envelope.

---

## 1. What TLA-J Guarantees (Inside the Envelope)

TLA-J divides assurance into two distinct layers corresponding to Phase I and Phase II of the architecture:

1. **Phase I — Offline Bounded Protocol Proof (`tlaj/compiler_z3.py`, `tlaj/mcs.py`):**
   * **Finite State-Space Decidability (Theorem 1):** Unbounded integers, open sets, and unbounded sequences are ungrammatical in `spec/tlaj-v1.ebnf`. Every well-typed `.tlaj` specification denotes a finite transition system.
   * **Bounded Safety (`Φ_k^safe`):** If Z3 returns `UNSAT` at horizon $k$, no reachable execution prefix of length $\le k$ from the declared initial state violates `TypeOK` or any `always`/`never` invariant.
   * **Bounded Fairness-Conditional Liveness (`Φ_{k,l}^live`):** Uses Proposition 1 quantifier-free `ENABLED(A_j)` encoding to prove absence of fair $(k, l)$-lasso counterexamples up to horizon $k$.
   * **Anti-Vacuity (§4.4):** Rejects dead actions (via reachability witnesses) and tautological or finite-domain-saturated safety invariants (via guard-drop and relational-tightening mutation testing).
   * **Fault Localization (§5.3, Eq. 7):** Extracts Minimal Correction Subsets (MCS) via Mode 1 (over-constrained action relaxation) and Mode 2 (SAT trace clamping + partial MaxSMT) into Informal Trace Format (ITF) JSON.

2. **Phase II — Runtime Conformance Envelope (`tlaj/ecl.py`, `tlaj/mcp_proxy.py`):**
   * Treats the autonomous LLM agent as an **untrusted proposer** of actions.
   * Rejects out-of-topology actions, out-of-bounds parameters, missing `@ask_first` human approvals, and failed `require(...)` guards evaluated against live projected state $\pi(\sigma)$ *before* concrete dispatch.
   * Eliminates intra-ECL read-modify-write and TOCTOU races on overlapping variables via deadlock-free lexicographical **two-phase read/write set locking (2PL)**, while allowing disjoint actions to run concurrently.
   * Detects post-execution frame violations and transition mismatches against the compiled relation $T_A(s, s', p)$, invoking compensating rollbacks and updating the online **Dirichlet-prior MDP shield**.

---

## 2. Trusted Computing Base (TCB)

The soundness of TLA-J reduces to five components—**nothing about the LLM is trusted**:

1. **Frontend (`tlaj/parser.py`, `tlaj/checker.py`):** Enforces canonical syntax, static typing, and finite bounds.
2. **Translators (`tlaj/compiler_z3.py`, `tlaj/compiler_tla.py`):** Syntax-directed encoders to QF-SMT and Apalache-annotated TLA+ (designed for differential cross-checking against TLC/Apalache).
3. **Off-the-shelf SMT solver:** Microsoft Z3 (and optionally TLC/Apalache for differential checking).
4. **Runtime Conformance Monitor (`tlaj/ecl.py`):** Lock manager, evaluator, and post-state checker.
5. **Host OS, Python runtime, and State-Binding Adapters $\pi(\sigma)$.**

---

## 3. Explicit Non-Goals & Known Holes (Outside the Envelope)

| Failure Class | Why Offline Proof Alone Doesn't Close It | TLA-J Mitigation & Residual Risk |
|---|---|---|
| **Bounded Horizon ($> k$)** | BMC proves safety/liveness up to depth $k$, not unbounded traces. | Pick $k \ge 2 	imes$ agent plan horizon, or export to TLA+ (`tlaj compile`) for full TLC / Apalache inductive checking. |
| **Fairness Fidelity** | Liveness under `@fair_weak` / `@fair_strong` assumes the external scheduler/API actually grants fair progress. | If an external service permanently hangs, offline liveness proofs cannot force recovery; the runtime shield flags repeated transition faults. |
| **Specification Fidelity** | Anti-vacuity removes tautologies, *not* misunderstandings of business intent ("verified the wrong rule"). | Keep `.tlaj` contracts compact and human-auditable; review policies with domain stakeholders before deployment. |
| **Buggy State Projection $\pi(\sigma)$** | Conformance holds only relative to $\pi(\sigma)$. If an adapter reads the wrong DB column or misses an out-of-band channel, enforcement is blind to that channel. | Test state-binding adapters independently and restrict write credentials so agents cannot bypass the ECL proxy. |
| **Post-Check External Clearing Races** | The ECL's 2PL locks serialize *all agents routing through the ECL*, not external third parties mutating an external bank or ERP between check and clearing. | Production integrations **must** pair the ECL with downstream idempotency keys, optimistic version tokens (`state_version`), hold tokens, or two-phase commits. |
| **Unmodeled Network / Partial Failures** | A concrete API can time out after partially committing a write. | Stage 6 (`DirichletMDPShield`) provides *probabilistic* risk gating and compensating rollback hooks—strictly weaker than an offline deductive proof. |
