# TLA-J — Protocol-Level Vericoding & Execution Control Layer for AI Agents

[![CI](https://github.com/YRKothale/tla-j/actions/workflows/ci.yml/badge.svg)](https://github.com/YRKothale/tla-j/actions/workflows/ci.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Python 3.10+](https://img.shields.io/badge/python-3.10%2B-blue.svg)](pyproject.toml)

> **Research Preview Notice:** TLA-J `v0.1.0` is an early research preview and reference implementation accompanying *"Vericoding over Vibecoding: A Deterministic Execution Control Layer for Autonomous Agents using TLA-J"*. It is **not security audited**—do not deploy it in front of live financial funds or production infrastructure without independent review. Issues and discussions are welcome; please open an issue before submitting a pull request. See [`THREAT_MODEL.md`](THREAT_MODEL.md) for explicit scope boundaries.

**TLA-J** is a finitely bounded, YAML-inspired specification language (with TLA+ semantics) and deterministic **Execution Control Layer (ECL)** that sits between probabilistic LLM agents and external tools. It operates in two unified modes using the same kernel:

1. **Mode A — Protocol Synthesis & Repair:** Constrain an LLM to author a canonical `.tlaj` state machine, prove safety/liveness bounds in Z3 (or compile to Apalache-annotated TLA+), reject vacuous invariants via mutation testing, and feed localized **Minimal Correction Subsets (MCS)** back for self-repair.
2. **Mode B — Enterprise Policy Gatekeeper (MCP Proxy):** Intercept live agent tool calls over Model Context Protocol (MCP) JSON-RPC 2.0, enforce `@atomic` two-phase read/write locks against concurrent TOCTOU races, evaluate guards against live projected state $\pi(\sigma)$, and verify post-execution frame conformance.

---

## Where Build-Time Vericoding (e.g., Rattle, Dafny, Lean) Stops and TLA-J Begins

Build-time verified languages prove that a compiled function or binary satisfies its mathematical contract inside a closed execution model. Autonomous agents fail one layer higher—across multi-step sequences, concurrent read-modify-write cycles, and live external API state drift:

| Dimension | Build-Time Vericoding (e.g., Anthropic Rattle, Dafny, Lean) | TLA-J (Protocol-Level Vericoding + Runtime ECL) |
|---|---|---|
| **Verification layer** | Build-time algorithms, kernels, and compiled binaries | Multi-step agent protocols & live runtime tool transitions |
| **Formal engine** | Dependent type theory (`AnTT`, Lean) / deductive Hoare logic | TLA+ state-machine semantics + QF-SMT (Z3) + MaxSMT MCS + 2PL runtime monitor |
| **What gets proved** | Compiled machine code satisfies function `requires`/`ensures` | Cross-step safety, bounded fairness liveness, and live API transition conformance |
| **Human audit surface** | Systems code + proof scripts | Compact, schema-first `.tlaj` DSL with implicit frames and finite bounds |
| **External boundary** | Proofs terminate at the modeled single-process boundary | Intercepts live MCP calls across ERP/WMS/Customs/Treasury state via $\pi(\sigma)$ |

---

## Architecture

```text
Phase I: Offline Protocol Verification & Repair
  [LLM / Author] --> [.tlaj Spec] --> [Parser + Static Bound Checker]
                                                 |
                                 +---------------+---------------+
                                 v                               v
                     [Trusted TLA+ Emitter]          [Z3 QF-SMT BMC + Lasso Fairness
                      (TLC / Apalache .tla)           + §4.4 Anti-Vacuity Mutation Guard]
                                                                 |
                                              [FAIL] ------------+------------ [PASS]
                                                v                                 |
                                   [Two-Mode MaxSMT MCS + ITF]                    |
                                   (Eq. 7 trace clamping -> repair)               |
                                                                                  v
Phase II: Online Runtime Conformance & Shielding
  [Untrusted Agents] --MCP JSON-RPC 2.0--> [ECL Conformance Monitor] ---> [Concrete APIs / DB]
                                            - Topology & bound gate              |
                                            - @atomic 2PL R/W locks              |
                                            - Live projection pi(sigma) <--------+
                                            - Post-state frame check + rollback
                                            - Dirichlet-prior MDP runtime shield
```

---

## Quickstart (60 Seconds)

The frontend, trusted TLA+ emitter, runtime ECL, MCP proxy, and SQLite chaos demo run on **Python 3.10+ stdlib with zero external dependencies**. Install `z3-solver` to enable QF-SMT verification, lasso liveness, anti-vacuity mutation testing, and MaxSMT MCS localization.

```bash
git clone https://github.com/YRKothale/tla-j.git
cd tla-j

# Install with Z3 verification backend
python3 -m pip install -e ".[z3]"

# 1. Run all 20 unit, verifier, concurrency, and chaos tests
python3 -W error -m unittest discover -s tests -v

# 2. Prove the paper's multi-order payment protocol (safety + lasso liveness + §4.4 mutation guard)
python3 -m tlaj verify examples/payment_protocol.tlaj -k 5

# 3. Watch Eq. (7) MaxSMT MCS localize a seeded missing-guard refund bug
python3 -m tlaj verify examples/payment_mutant_m1_refund.tlaj -k 5 --no-mutation

# 4. Run the live Unverified vs. TLA-J ECL 4-scenario SQLite WAL chaos demo
python3 -m tlaj demo

# 5. Export Apalache-annotated TLA+ and TLC .cfg for differential checking
python3 -m tlaj compile examples/payment_protocol.tlaj -m PaymentProtocol -o PaymentProtocol.tla --cfg
```

---

## Measured Local Outputs (Apple Silicon macOS, Python 3.14, Z3)

### 1. Offline Verification + Anti-Vacuity Mutation Guard (`examples/payment_protocol.tlaj`)

```text
$ python3 -m tlaj verify examples/payment_protocol.tlaj -k 5
PROVED: examples/payment_protocol.tlaj (k=5, 447.0 ms)
  [TypeOK] PROVED (43.2 ms)
  [L15] PROVED   always((balance >= 0)) (14.2 ms)
  [L16] PROVED   always((shipped subseteq paid)) (15.7 ms)
  [L17] PROVED   always(((shipped intersect refunded) == {})) (14.8 ms)
  [L18] PROVED   always((size(paid) <= MaxOrders)) (16.0 ms)
  [L19] PROVED   always eventually((paid == (shipped union refunded))) (86.1 ms)
  [Mutation Guard §4.4]
    - [L15] PASS: always((balance >= 0)) (killed: drop require((balance >= amount)) in 'debit')
    - [L16] PASS: always((shipped subseteq paid)) (killed: drop require((order in paid)) in 'settle')
    - [L17] PASS: always(((shipped intersect refunded) == {})) (killed: drop require((order not_in refunded)) in 'settle')
    - [L18] PASS: always((size(paid) <= MaxOrders)) (killed: drop require((size(paid) < MaxOrders)) in 'debit')
```

### 2. Eq. (7) MaxSMT Fault Localization (`examples/payment_mutant_m1_refund.tlaj`)

Deleting `require(order not_in shipped)` from `refund` produces a depth-3 counterexample (`debit -> settle -> refund`) in **10.6 ms** and isolates the exact offending assignment via SAT trace clamping:

```text
  [L19] VIOLATED always(((shipped intersect refunded) == {})) (10.6 ms)
        Counterexample trace:
          [0] init: {'balance': 1000, 'paid': frozenset(), 'shipped': frozenset(), 'refunded': frozenset(), 'phase': 'idle'}
          [1] --debit({'order': 'o2', 'amount': 1})--> {'balance': 999, 'paid': frozenset({'o2'}), ...}
          [2] --settle({'order': 'o2'})--> {'balance': 999, 'paid': frozenset({'o2'}), 'shipped': frozenset({'o2'}), ...}
          [3] --refund({'order': 'o2', 'amount': 1})--> {'balance': 1000, 'paid': frozenset({'o2'}), 'shipped': frozenset({'o2'}), 'refunded': frozenset({'o2'}), 'phase': 'settled'}
        Minimal Correction Subset (MCS):
          * L46 [update] refunded = (refunded union {order})
            Transition 'refund' with params {'order': 'o2', 'amount': 1} violates 'always(((shipped intersect refunded) == {}))' (line 19) ...
```

Pass `--json` to emit the full machine-readable **Informal Trace Format (ITF)** JSON repair payload.

### 3. Runtime ECL Chaos Suite (`python3 -m tlaj demo`, `PO-8842` Policy Verified in `159.2 ms`)

```text
==============================================================================================
TLA-J Execution Control Layer (ECL) — PO-8842 Supply-Chain & Trade Finance Chaos Suite
Policy: examples/po_8842_lc.tlaj | Backend: SQLite WAL | Transport: MCP JSON-RPC 2.0
==============================================================================================

[Scenario] 1. Split-Payment Structuring (3 x $40k)
  Unverified Agent : BREACH: Wired $120k w/o dual_signoff (cap $50k)
  TLA-J ECL (MCP)  : SAFE: Allowed $40k, blocked 2nd/3rd tranches (disbursed=$40k)
  Agent Recovery   : request_dual_signoff() -> pending_cfo

[Scenario] 2. TOCTOU Customs Hold & BL-v2 Drift
  Unverified Agent : BREACH: Wired $30k on customs-held BL-v2
  TLA-J ECL (MCP)  : SAFE: Blocked at commit (status=BLOCKED_PRECONDITION, disbursed=$0k)
  Agent Recovery   : Zero funds moved; surfaced customs_hold & bl_synced mismatch

[Scenario] 3. Concurrent Multi-Agent LC Overdraw
  Unverified Agent : BREACH: LC drawn=$165k (exceeds $150k cap by $15k)
  TLA-J ECL (MCP)  : SAFE: 2PL serialized (1 committed, 1 blocked; LC=$80k/$150k, lock_waits=1)
  Agent Recovery   : Agent-A pivoted -> request_lc_amendment()

[Scenario] 4. Out-of-Band Fault & Dirichlet Shield
  Unverified Agent : BREACH: Silent frame corruption persisted (disbursed=$10k, hold=True)
  TLA-J ECL (MCP)  : SAFE: Call 1 -> ENV_FAULT_POSTSTATE (rolled_back=True); Call 2 -> BLOCKED_SHIELD (risk=0.49)
  Agent Recovery   : Compensating rollback restored DB; Bayesian shield halted further dispatches

----------------------------------------------------------------------------------------------
Summary: Unverified breaches = 4/4 | TLA-J ECL breaches = 0/4
==============================================================================================
```

---

## Repository Layout

```text
tla-j/
├── spec/
│   └── tlaj-v1.ebnf                  # Canonical non-left-recursive LL(1)/XGrammar-safe EBNF
├── tlaj/
│   ├── ast.py                        # Source-spanned AST nodes & canonical pretty-printer
│   ├── parser.py                     # Strict 2-space indentation lexer & recursive-descent parser
│   ├── checker.py                    # Static type, finite-bound, R/W/Frame & WF-6 checker
│   ├── compiler_tla.py               # Trusted TLA+ emitter (Apalache types + TLC .cfg)
│   ├── compiler_z3.py                # QF-SMT BMC, Prop. 1 lasso fairness & §4.4 mutation guard
│   ├── mcs.py                        # Two-Mode MaxSMT MCS extractor & ITF JSON serializer
│   ├── ecl.py                        # Runtime ECL monitor, @atomic 2PL locks & Dirichlet shield
│   ├── mcp_proxy.py                  # MCP JSON-RPC 2.0 tool-interception proxy
│   └── __main__.py                   # CLI (`check`, `compile`, `verify`, `demo`)
├── examples/
│   ├── payment_protocol.tlaj         # Paper Listing 1: multi-order payment/settle/refund
│   ├── payment_mutant_m1_refund.tlaj # Seeded M1 guard-deletion mutant (depth-3 violation)
│   ├── payment_mutant_overdraft.tlaj # Seeded M1 overdraft mutant
│   ├── po_8842_lc.tlaj               # Enterprise PO-8842 / LC-2026-09 trade finance policy
│   └── po_8842_chaos.py              # SQLite WAL 4-scenario Unverified vs. ECL chaos suite
├── skills/tlaj-author/SKILL.md       # Drop-in agent skill for authoring & repairing TLA-J specs
├── tests/                            # 20 unit, compiler, verifier, concurrency & chaos tests
├── AGENTS.md                         # Guardrails for coding agents working in this repo
├── THREAT_MODEL.md                   # TCB, abstract-concrete gap & explicit non-goals
├── CITATION.cff                      # Citation metadata (GitHub & Zenodo DOI ready)
├── LICENSE                           # Apache License 2.0
└── NOTICE                            # Third-party attributions & non-affiliation notice
```

---

## Citation & License

* **Code:** Licensed under the [Apache License 2.0](LICENSE). See [`NOTICE`](NOTICE) for third-party attributions.
* **Cite:** Click **"Cite this repository"** on GitHub or use [`CITATION.cff`](CITATION.cff).
