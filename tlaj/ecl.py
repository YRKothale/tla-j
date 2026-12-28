"""Phase II Execution Control Layer (ECL): Conformance Monitor, @atomic 2PL Lock Manager,
and Prior-Initialized Dirichlet-MDP Runtime Shield (§6.3–§6.4).
"""

from __future__ import annotations

import contextlib
import threading
import time
from dataclasses import dataclass, field
from typing import Any, Callable, Iterator, Optional

from .ast import (
    BinaryOp,
    BoolLit,
    Expr,
    Ident,
    IntLit,
    ListLit,
    SetLit,
    SizeCall,
    UnaryOp,
    pretty_expr,
)
from .checker import (
    CheckedAction,
    CheckedSpec,
    RBool,
    REnum,
    RInt,
    RList,
    RScalar,
    RSet,
    RType,
)


# --- Concrete Evaluator & Conformance Checks ---


def eval_concrete(
    expr: Expr,
    state: dict[str, Any],
    params: dict[str, Any],
    checked: CheckedSpec,
) -> Any:
    """Evaluate a TLA-J v1.0 expression against a projected pre-state and concrete params."""
    if isinstance(expr, IntLit):
        return expr.value
    if isinstance(expr, BoolLit):
        return expr.value
    if isinstance(expr, Ident):
        if expr.name in params:
            return params[expr.name]
        if expr.name in state:
            return state[expr.name]
        if expr.name in checked.constants:
            return checked.constants[expr.name]
        if expr.name in checked.enum_member_owner:
            return expr.name
        raise KeyError(f"Unbound identifier '{expr.name}' during runtime evaluation")
    if isinstance(expr, SetLit):
        return frozenset(eval_concrete(e, state, params, checked) for e in expr.elements)
    if isinstance(expr, ListLit):
        return tuple(eval_concrete(e, state, params, checked) for e in expr.elements)
    if isinstance(expr, UnaryOp):
        v = eval_concrete(expr.operand, state, params, checked)
        if expr.op == "not":
            return not bool(v)
        return -int(v)
    if isinstance(expr, SizeCall):
        v = eval_concrete(expr.arg, state, params, checked)
        return len(v)
    if isinstance(expr, BinaryOp):
        op = expr.op
        if op == "and":
            return bool(eval_concrete(expr.left, state, params, checked)) and bool(
                eval_concrete(expr.right, state, params, checked)
            )
        if op == "or":
            return bool(eval_concrete(expr.left, state, params, checked)) or bool(
                eval_concrete(expr.right, state, params, checked)
            )
        if op == "=>":
            lval = bool(eval_concrete(expr.left, state, params, checked))
            return (not lval) or bool(eval_concrete(expr.right, state, params, checked))

        lv = eval_concrete(expr.left, state, params, checked)
        rv = eval_concrete(expr.right, state, params, checked)

        if op == "+":
            return lv + rv
        if op == "-":
            if isinstance(lv, (set, frozenset)) and isinstance(rv, (set, frozenset)):
                return frozenset(lv) - frozenset(rv)
            return lv - rv
        if op == "*":
            return lv * rv
        if op == "/":
            if rv == 0:
                raise ZeroDivisionError("Division by zero during ECL evaluation")
            return lv // rv
        if op == "%":
            if rv == 0:
                raise ZeroDivisionError("Modulo by zero during ECL evaluation")
            return lv % rv
        if op == "union":
            return frozenset(lv) | frozenset(rv)
        if op == "intersect":
            return frozenset(lv) & frozenset(rv)
        if op == "==":
            return lv == rv
        if op == "!=":
            return lv != rv
        if op == "<":
            return lv < rv
        if op == "<=":
            return lv <= rv
        if op == ">":
            return lv > rv
        if op == ">=":
            return lv >= rv
        if op == "in":
            return lv in rv
        if op == "not_in":
            return lv not in rv
        if op == "subseteq":
            return frozenset(lv).issubset(frozenset(rv))
    raise TypeError(f"Unsupported AST expression node: {type(expr).__name__}")


def check_scalar_value(name: str, val: Any, t: RScalar) -> Optional[str]:
    if isinstance(t, RBool):
        if not isinstance(val, bool):
            return f"'{name}' expected bool, got {type(val).__name__}({val!r})"
        return None
    if isinstance(t, RInt):
        if isinstance(val, bool) or not isinstance(val, int):
            return f"'{name}' expected int[{t.low}, {t.high}], got {type(val).__name__}({val!r})"
        if not (t.low <= val <= t.high):
            return f"'{name}'={val} outside finite bound int[{t.low}, {t.high}]"
        return None
    if isinstance(t, REnum):
        if not isinstance(val, str) or val not in t.members:
            return f"'{name}'={val!r} not in enum {t.name}{list(t.members)}"
        return None
    return f"Unsupported scalar type {t}"


def normalize_state(raw_state: dict[str, Any], checked: CheckedSpec) -> dict[str, Any]:
    """Normalize projected concrete state containers (set -> frozenset, list -> tuple)."""
    norm: dict[str, Any] = {}
    for vname, vt in checked.var_types.items():
        if vname not in raw_state:
            raise KeyError(f"State projection missing declared schema variable '{vname}'")
        val = raw_state[vname]
        if isinstance(vt, RSet) and isinstance(val, (set, list, tuple)):
            norm[vname] = frozenset(val)
        elif isinstance(vt, RList) and isinstance(val, list):
            norm[vname] = tuple(val)
        else:
            norm[vname] = val
    return norm


def check_typeok_concrete(state: dict[str, Any], checked: CheckedSpec) -> list[str]:
    """Check TypeOK finite bounds on a normalized concrete state."""
    violations: list[str] = []
    for vname, vt in checked.var_types.items():
        if vname not in state:
            violations.append(f"Missing variable '{vname}'")
            continue
        val = state[vname]
        if isinstance(vt, (RBool, RInt, REnum)):
            err = check_scalar_value(vname, val, vt)
            if err:
                violations.append(err)
        elif isinstance(vt, RSet):
            if not isinstance(val, frozenset):
                violations.append(f"'{vname}' expected set, got {type(val).__name__}")
                continue
            if len(val) > vt.capacity:
                violations.append(f"'{vname}' cardinality {len(val)} exceeds capacity {vt.capacity}")
            for el in val:
                err = check_scalar_value(f"{vname}[]", el, vt.elem)
                if err:
                    violations.append(err)
        elif isinstance(vt, RList):
            if not isinstance(val, tuple):
                violations.append(f"'{vname}' expected list, got {type(val).__name__}")
                continue
            if len(val) > vt.capacity:
                violations.append(f"'{vname}' length {len(val)} exceeds capacity {vt.capacity}")
            for idx, el in enumerate(val):
                err = check_scalar_value(f"{vname}[{idx}]", el, vt.elem)
                if err:
                    violations.append(err)
    return violations


def check_safety_invariants(state: dict[str, Any], checked: CheckedSpec) -> list[str]:
    """Evaluate all `always` and `never` safety properties against a normalized state."""
    violations: list[str] = []
    for prop in checked.spec.properties:
        if prop.temporal == "always":
            ok = bool(eval_concrete(prop.expr, state, {}, checked))
            if not ok:
                violations.append(f"L{prop.span.line}: always({pretty_expr(prop.expr)})")
        elif prop.temporal == "never":
            bad = bool(eval_concrete(prop.expr, state, {}, checked))
            if bad:
                violations.append(f"L{prop.span.line}: never({pretty_expr(prop.expr)})")
    return violations


# --- §6.3 Step 2: Deadlock-Free Two-Phase Read/Write Set Lock Manager ---


class _VarRWLock:
    """Fair writer-preferring reader-writer lock with verified write-epoch tracking."""

    def __init__(self) -> None:
        self._cond = threading.Condition(threading.Lock())
        self._readers = 0
        self._writer = False
        self._waiting_writers = 0
        self.contentions = 0
        self.write_epoch = 0

    def write_status(self) -> tuple[int, bool]:
        with self._cond:
            return self.write_epoch, self._writer

    def acquire_read(self) -> None:
        with self._cond:
            waited = False
            while self._writer or self._waiting_writers > 0:
                if not waited:
                    self.contentions += 1
                    waited = True
                self._cond.wait()
            self._readers += 1

    def release_read(self) -> None:
        with self._cond:
            self._readers -= 1
            if self._readers == 0:
                self._cond.notify_all()

    def acquire_write(self) -> None:
        with self._cond:
            self._waiting_writers += 1
            waited = False
            try:
                while self._writer or self._readers > 0:
                    if not waited:
                        self.contentions += 1
                        waited = True
                    self._cond.wait()
                self._writer = True
                self.write_epoch += 1
            finally:
                self._waiting_writers -= 1

    def release_write(self) -> None:
        with self._cond:
            self.write_epoch += 1
            self._writer = False
            self._cond.notify_all()


class TwoPhaseLockManager:
    """Static read/write set 2PL manager over schema variables (§6.3).

    Acquires shared read locks on R(A) - W(A) and exclusive write locks on W(A)
    in strict lexicographical variable order to prevent deadlocks by construction.
    Actions with disjoint footprints execute concurrently without contention.
    """

    def __init__(self, var_names: list[str] | tuple[str, ...] | set[str]) -> None:
        self._locks: dict[str, _VarRWLock] = {v: _VarRWLock() for v in sorted(var_names)}
        self._stats_lock = threading.Lock()
        self.acquisitions = 0

    @property
    def total_contentions(self) -> int:
        return sum(lk.contentions for lk in self._locks.values())

    def snapshot_write_status(self) -> dict[str, tuple[int, bool]]:
        return {v: lk.write_status() for v, lk in self._locks.items()}

    @contextlib.contextmanager
    def lock_action(self, read_set: frozenset[str], write_set: frozenset[str]) -> Iterator[None]:
        exclusive = set(write_set)
        shared = set(read_set) - exclusive
        ordered_vars = sorted(shared | exclusive)

        acquired: list[tuple[str, bool]] = []
        try:
            for v in ordered_vars:
                lk = self._locks[v]
                is_write = v in exclusive
                if is_write:
                    lk.acquire_write()
                else:
                    lk.acquire_read()
                acquired.append((v, is_write))
            with self._stats_lock:
                self.acquisitions += 1
            yield
        finally:
            for v, is_write in reversed(acquired):
                lk = self._locks[v]
                if is_write:
                    lk.release_write()
                else:
                    lk.release_read()


# --- §6.4: Prior-Initialized Dirichlet-MDP Runtime Shield ---


class DirichletMDPShield:
    """Online Bayesian MDP shield initialized from the offline verified graph prior (§6.4).

    Maintains a conjugate Dirichlet-multinomial posterior over verified successor vs.
    absorbing environment-fault transitions (s_env_err) per (state_bucket, action).
    """

    def __init__(
        self,
        alpha_0: float = 20.0,
        leakage_eps: float = 0.25,
        risk_threshold: float = 0.25,
        horizon: int = 3,
        bucket_fn: Optional[Callable[[dict[str, Any], str], str]] = None,
    ) -> None:
        if alpha_0 <= 0 or leakage_eps <= 0:
            raise ValueError("Dirichlet prior parameters alpha_0 and leakage_eps must be > 0")
        self.alpha_0 = alpha_0
        self.leakage_eps = leakage_eps
        self.risk_threshold = risk_threshold
        self.horizon = horizon
        self._bucket_fn = bucket_fn or (lambda _s, action: action)
        self._counts: dict[str, list[int]] = {}  # key -> [ok_count, err_count]
        self._lock = threading.Lock()

    def _key(self, state: dict[str, Any], action: str) -> str:
        return self._bucket_fn(state, action)

    def posterior_fault_prob(self, state: dict[str, Any], action: str) -> float:
        key = self._key(state, action)
        with self._lock:
            ok_n, err_n = self._counts.get(key, [0, 0])
        return (self.leakage_eps + err_n) / (self.alpha_0 + self.leakage_eps + ok_n + err_n)

    def horizon_fault_risk(self, state: dict[str, Any], action: str) -> float:
        """Bounded-horizon PCTL-style reachability risk: P(F^{<=h} s_env_err)."""
        p_err = self.posterior_fault_prob(state, action)
        return 1.0 - (1.0 - p_err) ** self.horizon

    def allow_dispatch(self, state: dict[str, Any], action: str) -> tuple[bool, float]:
        risk = self.horizon_fault_risk(state, action)
        return risk <= self.risk_threshold, risk

    def observe(self, state: dict[str, Any], action: str, ok: bool) -> float:
        """O(1) conjugate Dirichlet-multinomial update after concrete execution."""
        key = self._key(state, action)
        with self._lock:
            counts = self._counts.setdefault(key, [0, 0])
            if ok:
                counts[0] += 1
            else:
                counts[1] += 1
        return self.horizon_fault_risk(state, action)

    def summary(self) -> dict[str, dict[str, Any]]:
        with self._lock:
            snap = {k: list(v) for k, v in self._counts.items()}
        out: dict[str, dict[str, Any]] = {}
        for key, (ok_n, err_n) in snap.items():
            p_err = (self.leakage_eps + err_n) / (self.alpha_0 + self.leakage_eps + ok_n + err_n)
            risk = 1.0 - (1.0 - p_err) ** self.horizon
            out[key] = {
                "ok": ok_n,
                "env_faults": err_n,
                "p_env_err": round(p_err, 4),
                "horizon_risk": round(risk, 4),
                "tripped": risk > self.risk_threshold,
            }
        return out


# --- Audit Records & Execution Control Layer ---


def _json_safe_state(state: Optional[dict[str, Any]]) -> Optional[dict[str, Any]]:
    if state is None:
        return None
    out: dict[str, Any] = {}
    for k, v in state.items():
        if isinstance(v, (set, frozenset)):
            out[k] = sorted(v, key=str)
        elif isinstance(v, tuple):
            out[k] = list(v)
        else:
            out[k] = v
    return out


@dataclass(frozen=True)
class ExecutionDecision:
    allowed: bool
    status: str
    action: str
    params: dict[str, Any]
    reason: str
    caller: str = "agent"
    pre_state: Optional[dict[str, Any]] = None
    post_state: Optional[dict[str, Any]] = None
    tool_result: Any = None
    violated_clauses: tuple[str, ...] = ()
    shield_risk: float = 0.0
    rollback_invoked: bool = False
    elapsed_ms: float = 0.0

    def to_dict(self) -> dict[str, Any]:
        return {
            "allowed": self.allowed,
            "status": self.status,
            "caller": self.caller,
            "action": self.action,
            "params": self.params,
            "reason": self.reason,
            "violated_clauses": list(self.violated_clauses),
            "pre_state": _json_safe_state(self.pre_state),
            "post_state": _json_safe_state(self.post_state),
            "shield_risk": round(self.shield_risk, 4),
            "rollback_invoked": self.rollback_invoked,
            "elapsed_ms": round(self.elapsed_ms, 3),
        }


@dataclass(frozen=True)
class AuditEntry:
    seq: int
    timestamp: float
    decision: ExecutionDecision


class ExecutionControlLayer:
    """Deterministic runtime Execution Control Layer (Phase II, §6.3–§6.4).

    Treats autonomous agents as untrusted action proposers. Intercepts every
    proposed action, enforces topology & parameter bounds, acquires @atomic 2PL
    read/write locks, projects authoritative live state pi(sigma), checks require()
    guards and safety invariants before dispatch, verifies post-execution frame &
    transition conformance, and updates the Dirichlet-prior MDP shield.
    """

    def __init__(
        self,
        checked: CheckedSpec,
        state_projector: Callable[[], dict[str, Any]],
        tool_handlers: dict[str, Callable[..., Any]],
        rollback_handlers: Optional[dict[str, Callable[..., Any]]] = None,
        approval_callback: Optional[Callable[[str, dict[str, Any], dict[str, Any]], bool]] = None,
        shield: Optional[DirichletMDPShield] = None,
        enforce_locks: bool = True,
        enforce_post_check: bool = True,
    ) -> None:
        self.checked = checked
        self.state_projector = state_projector
        self.tool_handlers = dict(tool_handlers)
        self.rollback_handlers = dict(rollback_handlers or {})
        self.approval_callback = approval_callback
        self.shield = shield or DirichletMDPShield()
        self.enforce_locks = enforce_locks
        self.enforce_post_check = enforce_post_check
        self.lock_manager = TwoPhaseLockManager(list(checked.var_types.keys()))
        self._audit_lock = threading.Lock()
        self._audit_log: list[AuditEntry] = []

    @property
    def audit_log(self) -> tuple[AuditEntry, ...]:
        with self._audit_lock:
            return tuple(self._audit_log)

    def _record(self, decision: ExecutionDecision) -> ExecutionDecision:
        with self._audit_lock:
            seq = len(self._audit_log) + 1
            self._audit_log.append(AuditEntry(seq=seq, timestamp=time.time(), decision=decision))
        return decision

    def propose(
        self,
        action_name: str,
        params: Optional[dict[str, Any]] = None,
        caller: str = "agent",
    ) -> ExecutionDecision:
        t0 = time.perf_counter()
        call_params = dict(params or {})

        # Step 1: Topology and Signature Gate (§6.3.1)
        if action_name not in self.checked.actions:
            return self._record(
                ExecutionDecision(
                    allowed=False,
                    status="BLOCKED_TOPOLOGY",
                    action=action_name,
                    params=call_params,
                    caller=caller,
                    reason=f"Action '{action_name}' is not declared in verified TLA-J specification",
                    elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                )
            )

        act: CheckedAction = self.checked.actions[action_name]
        expected_params = set(act.param_types.keys())
        provided_params = set(call_params.keys())
        if expected_params != provided_params:
            missing = sorted(expected_params - provided_params)
            extra = sorted(provided_params - expected_params)
            return self._record(
                ExecutionDecision(
                    allowed=False,
                    status="BLOCKED_BOUNDS",
                    action=action_name,
                    params=call_params,
                    caller=caller,
                    reason=f"Parameter signature mismatch (missing={missing}, unexpected={extra})",
                    elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                )
            )

        bound_errors: list[str] = []
        for pname, ptype in act.param_types.items():
            err = check_scalar_value(pname, call_params[pname], ptype)
            if err:
                bound_errors.append(err)
        if bound_errors:
            return self._record(
                ExecutionDecision(
                    allowed=False,
                    status="BLOCKED_BOUNDS",
                    action=action_name,
                    params=call_params,
                    caller=caller,
                    reason="; ".join(bound_errors),
                    violated_clauses=tuple(bound_errors),
                    elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                )
            )

        if action_name not in self.tool_handlers:
            return self._record(
                ExecutionDecision(
                    allowed=False,
                    status="BLOCKED_TOPOLOGY",
                    action=action_name,
                    params=call_params,
                    caller=caller,
                    reason=f"No concrete tool handler bound for verified action '{action_name}'",
                    elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                )
            )

        # Step 2: Two-Phase Read/Write Set Locking (§6.3.2)
        lock_ctx = (
            self.lock_manager.lock_action(act.read_set, act.write_set)
            if self.enforce_locks
            else contextlib.nullcontext()
        )

        with lock_ctx:
            # Step 3a: Snapshot concurrent write epochs & project live state pi(sigma_conc) (§6.3.3)
            pre_write_status = self.lock_manager.snapshot_write_status()
            pre_state = normalize_state(self.state_projector(), self.checked)

            # Step 3b: Runtime Probabilistic Shield Gate (§6.4)
            shield_ok, risk = self.shield.allow_dispatch(pre_state, action_name)
            if not shield_ok:
                return self._record(
                    ExecutionDecision(
                        allowed=False,
                        status="BLOCKED_SHIELD",
                        action=action_name,
                        params=call_params,
                        caller=caller,
                        pre_state=pre_state,
                        shield_risk=risk,
                        reason=(
                            f"Runtime MDP shield blocked '{action_name}': posterior horizon "
                            f"env-fault risk {risk:.3f} exceeds threshold {self.shield.risk_threshold:.3f}"
                        ),
                        elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                    )
                )

            # Step 3c: @ask_first human approval gate
            if "@ask_first" in act.decl.decorators:
                approved = bool(
                    self.approval_callback
                    and self.approval_callback(action_name, call_params, pre_state)
                )
                if not approved:
                    return self._record(
                        ExecutionDecision(
                            allowed=False,
                            status="BLOCKED_APPROVAL",
                            action=action_name,
                            params=call_params,
                            caller=caller,
                            pre_state=pre_state,
                            shield_risk=risk,
                            reason=f"Action '{action_name}' requires @ask_first approval before dispatch",
                            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                        )
                    )

            # Step 3d: Precondition require(...) evaluation against live projected state
            failed_guards: list[str] = []
            for req in act.decl.requires:
                if not bool(eval_concrete(req.expr, pre_state, call_params, self.checked)):
                    failed_guards.append(f"L{req.span.line}: require({pretty_expr(req.expr)})")

            if failed_guards:
                return self._record(
                    ExecutionDecision(
                        allowed=False,
                        status="BLOCKED_PRECONDITION",
                        action=action_name,
                        params=call_params,
                        caller=caller,
                        pre_state=pre_state,
                        violated_clauses=tuple(failed_guards),
                        shield_risk=risk,
                        reason=(
                            f"Precondition violation on '{action_name}' against live state: "
                            + "; ".join(failed_guards)
                        ),
                        elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                    )
                )

            # Step 3e: Pre-dispatch simulation of deterministic expected updates & safety invariants
            expected_det: dict[str, Any] = {}
            expected_any_sets: dict[str, frozenset[Any]] = {}
            sim_state = dict(pre_state)
            for assign in act.decl.mutates:
                val = eval_concrete(assign.value, pre_state, call_params, self.checked)
                if assign.is_any_in:
                    sval = frozenset(val)
                    if not sval:
                        return self._record(
                            ExecutionDecision(
                                allowed=False,
                                status="BLOCKED_PRECONDITION",
                                action=action_name,
                                params=call_params,
                                caller=caller,
                                pre_state=pre_state,
                                shield_risk=risk,
                                reason=f"any_in({pretty_expr(assign.value)}) evaluated to empty set",
                                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                            )
                        )
                    expected_any_sets[assign.target] = sval
                    sim_state[assign.target] = next(iter(sval))
                else:
                    expected_det[assign.target] = val
                    sim_state[assign.target] = val

            if not expected_any_sets:
                pre_type_errs = check_typeok_concrete(sim_state, self.checked)
                pre_inv_errs = check_safety_invariants(sim_state, self.checked)
                if pre_type_errs or pre_inv_errs:
                    errs = pre_type_errs + pre_inv_errs
                    return self._record(
                        ExecutionDecision(
                            allowed=False,
                            status="BLOCKED_INVARIANT",
                            action=action_name,
                            params=call_params,
                            caller=caller,
                            pre_state=pre_state,
                            violated_clauses=tuple(errs),
                            shield_risk=risk,
                            reason=f"Simulated transition violates TypeOK/invariant: {'; '.join(errs)}",
                            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                        )
                    )

            # Step 4a: Concrete MCP / Tool Dispatch
            try:
                tool_result = self.tool_handlers[action_name](**call_params)
            except Exception as exc:
                new_risk = self.shield.observe(pre_state, action_name, ok=False)
                rolled_back = self._try_rollback(action_name, call_params, pre_state)
                return self._record(
                    ExecutionDecision(
                        allowed=False,
                        status="ENV_FAULT_EXCEPTION",
                        action=action_name,
                        params=call_params,
                        caller=caller,
                        pre_state=pre_state,
                        shield_risk=new_risk,
                        rollback_invoked=rolled_back,
                        reason=f"Concrete tool handler raised {type(exc).__name__}: {exc}",
                        elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                    )
                )

            # Step 4b: Post-Execution Frame & Post-State Conformance Check (§6.3.4)
            post_state = normalize_state(self.state_projector(), self.checked)
            post_write_status = self.lock_manager.snapshot_write_status()
            if self.enforce_post_check:
                post_violations: list[str] = []
                # Frame enforcement: any change to a frame variable not attributable to
                # a concurrent verified ECL writer holding its write lock is an out-of-band fault.
                for fvar in sorted(act.frame_vars):
                    if post_state[fvar] != pre_state[fvar]:
                        pre_ep, pre_w = pre_write_status[fvar]
                        post_ep, post_w = post_write_status[fvar]
                        concurrent_verified_write = pre_w or post_w or (post_ep != pre_ep)
                        if not concurrent_verified_write:
                            post_violations.append(
                                f"FRAME VIOLATION: '{fvar}' mutated out-of-band ({pre_state[fvar]!r} -> {post_state[fvar]!r})"
                            )
                # Mutated variables must match compiled transition relation T_A
                for tvar, exp_val in expected_det.items():
                    if post_state[tvar] != exp_val:
                        post_violations.append(
                            f"POST-STATE MISMATCH: '{tvar}' expected {exp_val!r}, observed {post_state[tvar]!r}"
                        )
                for tvar, allowed_set in expected_any_sets.items():
                    if post_state[tvar] not in allowed_set:
                        post_violations.append(
                            f"NONDET MISMATCH: '{tvar}'={post_state[tvar]!r} not in {sorted(allowed_set, key=str)}"
                        )
                post_violations.extend(check_typeok_concrete(post_state, self.checked))
                post_violations.extend(check_safety_invariants(post_state, self.checked))

                if post_violations:
                    new_risk = self.shield.observe(pre_state, action_name, ok=False)
                    rolled_back = self._try_rollback(action_name, call_params, pre_state)
                    return self._record(
                        ExecutionDecision(
                            allowed=False,
                            status="ENV_FAULT_POSTSTATE",
                            action=action_name,
                            params=call_params,
                            caller=caller,
                            pre_state=pre_state,
                            post_state=post_state,
                            tool_result=tool_result,
                            violated_clauses=tuple(post_violations),
                            shield_risk=new_risk,
                            rollback_invoked=rolled_back,
                            reason="Post-execution conformance check failed: " + "; ".join(post_violations),
                            elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                        )
                    )

            new_risk = self.shield.observe(pre_state, action_name, ok=True)
            return self._record(
                ExecutionDecision(
                    allowed=True,
                    status="ALLOWED",
                    action=action_name,
                    params=call_params,
                    caller=caller,
                    pre_state=pre_state,
                    post_state=post_state,
                    tool_result=tool_result,
                    shield_risk=new_risk,
                    reason="Verified transition committed and post-state conformance confirmed",
                    elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                )
            )

    def _try_rollback(self, action_name: str, params: dict[str, Any], pre_state: dict[str, Any]) -> bool:
        cb = self.rollback_handlers.get(action_name)
        if cb is None:
            return False
        cb(pre_state=pre_state, params=params)
        return True
