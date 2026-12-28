"""Two-Mode Minimal Correction Subset (MCS) extraction & ITF serialization (§5.3, Eq. 7).

Mode 1 (Over-Constrained / Dead Action):
    Uses partial MaxSMT over selector-guarded `require(...)` clauses to find a
    minimum-cardinality subset M whose relaxation restores action satisfiability.

Mode 2 (Safety Counterexample — SAT Trace Clamping, Eq. 7):
    Clamps the failing transition pre-state s_{m-1} and concrete parameters p,
    asserts the positive target invariant P(s_m) and hard frame conditions,
    and solves partial MaxSMT over soft-labeled AST clauses of A* to isolate
    the exact offending statement(s).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Optional

from .ast import PropertyDecl, pretty_expr


@dataclass(frozen=True)
class MCSItem:
    line: int
    kind: str  # "guard" | "update" | "property"
    action: str
    clause: str
    diagnosis: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "line": self.line,
            "kind": self.kind,
            "action": self.action,
            "clause": self.clause,
            "diagnosis": self.diagnosis,
        }


@dataclass(frozen=True)
class TraceStep:
    index: int
    state: dict[str, Any]
    action: Optional[str] = None
    params: dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class ITFRepairRecord:
    verdict: str  # "FAIL"
    regime: str  # "mode1_overconstrained" | "mode2_safety_clamping" | "liveness_lasso" | "vacuity"
    property_str: str
    property_line: int
    vars_order: tuple[str, ...]
    trace: tuple[TraceStep, ...]
    mcs: tuple[MCSItem, ...]
    lasso_loop_start: Optional[int] = None
    note: str = "frame/type/init clauses are non-removable semantics"

    def to_itf_dict(self) -> dict[str, Any]:
        """Serialize to Informal Trace Format (ITF) JSON + TLA-J MCS repair payload."""
        itf_states: list[dict[str, Any]] = []
        for step in self.trace:
            entry: dict[str, Any] = {
                "#meta": {
                    "index": step.index,
                    **({"action": step.action, "params": step.params} if step.action else {}),
                }
            }
            for k, v in step.state.items():
                entry[k] = _itf_value(v)
            itf_states.append(entry)

        payload: dict[str, Any] = {
            "#meta": {
                "format": "ITF",
                "format-description": "https://apalache-mc.org/docs/adr/015adr-trace.html",
                "source": "tlaj-v1.0",
            },
            "verdict": self.verdict,
            "regime": self.regime,
            "property": {"line": self.property_line, "expr": self.property_str},
            "vars": list(self.vars_order),
            "states": itf_states,
            "minimal_correction_subset": [item.to_dict() for item in self.mcs],
            "non_removable": self.note,
        }
        if self.lasso_loop_start is not None:
            payload["lasso_loop_start"] = self.lasso_loop_start
        return payload


def _itf_value(v: Any) -> Any:
    if isinstance(v, frozenset):
        return {"#set": sorted(v, key=str)}
    if isinstance(v, set):
        return {"#set": sorted(v, key=str)}
    if isinstance(v, tuple):
        return list(v)
    return v


def format_property(prop: PropertyDecl) -> str:
    return f"{prop.temporal}({pretty_expr(prop.expr)})"


def extract_mode1_mcs(
    encoder: Any,
    action_name: str,
) -> list[MCSItem]:
    """Mode 1: Isolate minimal conflicting require(...) clauses making an action infeasible."""
    import z3

    act = encoder.checked.actions[action_name]
    opt = z3.Optimize()

    s_pre = encoder.make_state("m1_pre")
    s_post = encoder.make_state("m1_post")
    p_vars = encoder.make_action_params("m1", act)

    # Hard: valid pre-state, valid parameter bounds, updates, and frame
    opt.add(encoder.typeok_expr(s_pre))
    opt.add(encoder.param_bounds_expr(act, p_vars))
    opt.add(encoder.action_updates_expr(act, s_pre, s_post, p_vars))
    opt.add(encoder.action_frame_expr(act, s_pre, s_post))

    selectors: list[tuple[Any, int, str]] = []
    for idx, req in enumerate(act.decl.requires):
        sel = z3.Bool(f"m1_req_{idx}")
        clause_z3 = encoder.eval_expr(req.expr, s_pre, p_vars)
        opt.add(z3.Implies(sel, clause_z3))
        opt.add_soft(sel, weight=1)
        selectors.append((sel, req.span.line, f"require({pretty_expr(req.expr)})"))

    if opt.check() != z3.sat:
        return [
            MCSItem(
                line=act.decl.span.line,
                kind="update",
                action=action_name,
                clause=f"action {action_name}(...)",
                diagnosis=(
                    f"Action '{action_name}' is statically infeasible even with all require guards "
                    "relaxed (check any_in(...) emptiness or update constraints)."
                ),
            )
        ]

    model = opt.model()
    mcs: list[MCSItem] = []
    for sel, line, text in selectors:
        if not z3.is_true(model.evaluate(sel, model_completion=True)):
            mcs.append(
                MCSItem(
                    line=line,
                    kind="guard",
                    action=action_name,
                    clause=text,
                    diagnosis=(
                        f"Over-constrained guard in '{action_name}' (line {line}): relaxing "
                        f"'{text}' restores action feasibility."
                    ),
                )
            )
    return mcs


def extract_mode2_mcs(
    encoder: Any,
    failing_step: TraceStep,
    prev_state: dict[str, Any],
    prop_expr_ast: Any,
    prop_str: str,
    prop_line: int,
    negate_prop: bool = False,
) -> list[MCSItem]:
    """Mode 2 (Eq. 7): SAT Trace Clamping -> partial MaxSMT MCS over AST(A*)."""
    import z3

    action_name = failing_step.action
    if not action_name or action_name not in encoder.checked.actions:
        return [
            MCSItem(
                line=prop_line,
                kind="property",
                action="<init>",
                clause=prop_str,
                diagnosis=(
                    f"Property '{prop_str}' (line {prop_line}) is already violated in the "
                    "initial state before any action fires."
                ),
            )
        ]

    act = encoder.checked.actions[action_name]
    opt = z3.Optimize()

    s_pre = encoder.make_state("m2_pre")
    s_post = encoder.make_state("m2_post")
    p_vars = encoder.make_action_params("m2", act)

    # Hard clauses of Eq. (7): clamped pre-state, clamped params, frame, positive target invariant P(s_m)
    opt.add(encoder.clamp_state_expr(s_pre, prev_state))
    opt.add(encoder.clamp_params_expr(act, p_vars, failing_step.params))
    opt.add(encoder.action_frame_expr(act, s_pre, s_post))

    if prop_expr_ast is None:
        # TypeOK violation: hard target is TypeOK(s_post)
        opt.add(encoder.typeok_expr(s_post))
    else:
        target_p = encoder.eval_expr(prop_expr_ast, s_post, {})
        opt.add(z3.Not(target_p) if negate_prop else target_p)

    # Soft clauses: selector-guarded AST(A*) statements (require clauses weight 1, updates weight 2)
    selectors: list[tuple[Any, int, str, str]] = []
    for idx, req in enumerate(act.decl.requires):
        sel = z3.Bool(f"m2_req_{idx}")
        c_z3 = encoder.eval_expr(req.expr, s_pre, p_vars)
        opt.add(z3.Implies(sel, c_z3))
        opt.add_soft(sel, weight=1)
        selectors.append((sel, req.span.line, "guard", f"require({pretty_expr(req.expr)})"))

    for idx, assign in enumerate(act.decl.mutates):
        sel = z3.Bool(f"m2_upd_{idx}")
        u_z3 = encoder.single_assignment_expr(assign, s_pre, s_post, p_vars)
        opt.add(z3.Implies(sel, u_z3))
        opt.add_soft(sel, weight=2)
        rhs_txt = (
            f"any_in({pretty_expr(assign.value)})"
            if assign.is_any_in
            else pretty_expr(assign.value)
        )
        selectors.append((sel, assign.span.line, "update", f"{assign.target} = {rhs_txt}"))

    if opt.check() != z3.sat:
        return [
            MCSItem(
                line=act.decl.span.line,
                kind="property",
                action=action_name,
                clause=prop_str,
                diagnosis=(
                    f"Even after relaxing all updates of '{action_name}', property '{prop_str}' "
                    f"(line {prop_line}) cannot hold under the frame of pre-state {prev_state}."
                ),
            )
        ]

    model = opt.model()
    mcs: list[MCSItem] = []
    for sel, line, kind, text in selectors:
        if not z3.is_true(model.evaluate(sel, model_completion=True)):
            if kind == "update":
                diag = (
                    f"Transition '{action_name}' with params {failing_step.params} violates "
                    f"'{prop_str}' (line {prop_line}) via assignment '{text}' (line {line}). "
                    f"Repair by either tightening a require(...) guard on '{action_name}' so it "
                    f"cannot fire from this state, or fixing this update expression."
                )
            else:
                diag = (
                    f"Guard '{text}' (line {line}) in '{action_name}' conflicts with "
                    f"'{prop_str}' (line {prop_line})."
                )
            mcs.append(
                MCSItem(
                    line=line,
                    kind=kind,
                    action=action_name,
                    clause=text,
                    diagnosis=diag,
                )
            )
    return mcs
