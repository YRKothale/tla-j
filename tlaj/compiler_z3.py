"""Quantifier-Free SMT Bounded Model Checker, Proposition 1 Lasso Fairness,
and §4.4 Anti-Vacuity Mutation Guard for TLA-J v1.0 (Z3 backend).
"""

from __future__ import annotations

import itertools
import time
from dataclasses import dataclass, field
from typing import Any, Optional

from .ast import (
    ActionDecl,
    Assignment,
    BinaryOp,
    BoolLit,
    Expr,
    Ident,
    IntLit,
    ListLit,
    PropertyDecl,
    SetLit,
    SizeCall,
    Spec,
    UnaryOp,
    pretty_expr,
)
from .checker import (
    CheckedAction,
    CheckedSpec,
    RBool,
    REmptyList,
    REmptySet,
    REnum,
    RInt,
    RList,
    RScalar,
    RSet,
    RType,
    check,
)
from .mcs import (
    ITFRepairRecord,
    MCSItem,
    TraceStep,
    extract_mode1_mcs,
    extract_mode2_mcs,
    format_property,
)

MAX_SET_UNIVERSE = 128
MAX_ENUM_PARAMS = 64


class VerifierError(Exception):
    pass


@dataclass(frozen=True)
class Z3SetVal:
    elem_type: RScalar
    universe: tuple[Any, ...]
    bits: dict[Any, Any]  # universe_elem -> z3.BoolRef


@dataclass(frozen=True)
class Z3ListVal:
    elem_type: RScalar
    capacity: int
    length: Any  # z3.ArithRef
    slots: tuple[Any, ...]  # tuple[z3.ExprRef, ...]


@dataclass(frozen=True)
class PropertyResult:
    property_str: str
    line: int
    temporal: str
    status: str  # "PROVED" | "VIOLATED" | "UNKNOWN"
    elapsed_ms: float
    repair_record: Optional[ITFRepairRecord] = None


@dataclass(frozen=True)
class MutationGuardResult:
    property_str: str
    line: int
    passed: bool
    reason: str
    killing_mutant: Optional[str] = None


@dataclass(frozen=True)
class VerificationReport:
    k: int
    passed: bool
    typeok_result: PropertyResult
    property_results: tuple[PropertyResult, ...]
    unreachable_actions: tuple[str, ...]
    dead_action_records: tuple[ITFRepairRecord, ...]
    mutation_results: tuple[MutationGuardResult, ...]
    total_elapsed_ms: float

    def to_dict(self) -> dict[str, Any]:
        return {
            "k": self.k,
            "passed": self.passed,
            "total_elapsed_ms": round(self.total_elapsed_ms, 2),
            "typeok": {
                "status": self.typeok_result.status,
                "elapsed_ms": round(self.typeok_result.elapsed_ms, 2),
                **(
                    {"itf": self.typeok_result.repair_record.to_itf_dict()}
                    if self.typeok_result.repair_record
                    else {}
                ),
            },
            "properties": [
                {
                    "line": r.line,
                    "temporal": r.temporal,
                    "expr": r.property_str,
                    "status": r.status,
                    "elapsed_ms": round(r.elapsed_ms, 2),
                    **({"itf": r.repair_record.to_itf_dict()} if r.repair_record else {}),
                }
                for r in self.property_results
            ],
            "unreachable_actions": list(self.unreachable_actions),
            "dead_action_diagnostics": [r.to_itf_dict() for r in self.dead_action_records],
            "mutation_guard": [
                {
                    "line": m.line,
                    "expr": m.property_str,
                    "passed": m.passed,
                    "reason": m.reason,
                    "killing_mutant": m.killing_mutant,
                }
                for m in self.mutation_results
            ],
        }


def _scalar_universe(t: RScalar) -> tuple[Any, ...]:
    if isinstance(t, RBool):
        return (False, True)
    if isinstance(t, REnum):
        return t.members
    if isinstance(t, RInt):
        size = t.high - t.low + 1
        if size > MAX_SET_UNIVERSE:
            raise VerifierError(
                f"Set element universe int[{t.low}, {t.high}] has {size} elements "
                f"(exceeds QF finite-set limit {MAX_SET_UNIVERSE})."
            )
        return tuple(range(t.low, t.high + 1))
    raise TypeError(f"Unexpected scalar type: {t}")


def _z3_and(z3_mod: Any, clauses: list[Any]) -> Any:
    if not clauses:
        return z3_mod.BoolVal(True)
    if len(clauses) == 1:
        return clauses[0]
    return z3_mod.And(*clauses)


def _z3_or(z3_mod: Any, clauses: list[Any]) -> Any:
    if not clauses:
        return z3_mod.BoolVal(False)
    if len(clauses) == 1:
        return clauses[0]
    return z3_mod.Or(*clauses)


class Z3Encoder:
    """Quantifier-free SMT encoder for a CheckedSpec."""

    def __init__(self, checked: CheckedSpec) -> None:
        try:
            import z3
        except ImportError as exc:
            raise VerifierError(
                "z3-solver is required for verification. Install it with: pip install z3-solver"
            ) from exc
        self.z3 = z3
        self.checked = checked
        self.action_names: tuple[str, ...] = tuple(checked.actions.keys())
        self.enum_to_id: dict[str, dict[str, int]] = {
            dom: {m: idx for idx, m in enumerate(members)}
            for dom, members in checked.domains.items()
        }
        self.id_to_enum: dict[str, dict[int, str]] = {
            dom: {idx: m for idx, m in enumerate(members)}
            for dom, members in checked.domains.items()
        }

    # --- Symbolic state & parameter constructors ---

    def _make_scalar_var(self, name: str, t: RScalar) -> Any:
        if isinstance(t, RBool):
            return self.z3.Bool(name)
        return self.z3.Int(name)

    def make_state(self, prefix: str) -> dict[str, Any]:
        st: dict[str, Any] = {}
        for vname, vt in self.checked.var_types.items():
            if isinstance(vt, (RBool, RInt, REnum)):
                st[vname] = self._make_scalar_var(f"{prefix}_{vname}", vt)
            elif isinstance(vt, RSet):
                univ = _scalar_universe(vt.elem)
                bits = {u: self.z3.Bool(f"{prefix}_{vname}_has_{u}") for u in univ}
                st[vname] = Z3SetVal(elem_type=vt.elem, universe=univ, bits=bits)
            elif isinstance(vt, RList):
                length = self.z3.Int(f"{prefix}_{vname}_len")
                slots = tuple(
                    self._make_scalar_var(f"{prefix}_{vname}_at_{idx}", vt.elem)
                    for idx in range(vt.capacity)
                )
                st[vname] = Z3ListVal(
                    elem_type=vt.elem, capacity=vt.capacity, length=length, slots=slots
                )
            else:
                raise VerifierError(f"Unsupported variable type for '{vname}': {vt}")
        return st

    def make_action_params(self, prefix: str, act: CheckedAction) -> dict[str, Any]:
        return {
            p.name: self._make_scalar_var(f"{prefix}_{act.decl.name}_p_{p.name}", act.param_types[p.name])
            for p in act.decl.params
        }

    def _scalar_lit_z3(self, val: Any, t: RScalar) -> Any:
        if isinstance(t, RBool):
            return self.z3.BoolVal(bool(val))
        if isinstance(t, RInt):
            return self.z3.IntVal(int(val))
        if isinstance(t, REnum):
            return self.z3.IntVal(self.enum_to_id[t.name][str(val)])
        raise TypeError(f"Unsupported scalar literal {val!r} for {t}")

    def _scalar_bounds_z3(self, sym: Any, t: RScalar) -> Any:
        if isinstance(t, RBool):
            return self.z3.BoolVal(True)
        if isinstance(t, RInt):
            return self.z3.And(sym >= t.low, sym <= t.high)
        if isinstance(t, REnum):
            return self.z3.And(sym >= 0, sym < len(t.members))
        raise TypeError(f"Unsupported scalar type: {t}")

    # --- Init, TypeOK, State Equality, Clamping ---

    def init_expr(self, state: dict[str, Any]) -> Any:
        return self.clamp_state_expr(state, self.checked.init_values)

    def typeok_expr(self, state: dict[str, Any]) -> Any:
        clauses: list[Any] = []
        for vname, vt in self.checked.var_types.items():
            sym = state[vname]
            if isinstance(vt, (RBool, RInt, REnum)):
                clauses.append(self._scalar_bounds_z3(sym, vt))
            elif isinstance(vt, RSet):
                card = self._set_size_z3(sym)
                clauses.append(card <= vt.capacity)
            elif isinstance(vt, RList):
                clauses.append(self.z3.And(sym.length >= 0, sym.length <= vt.capacity))
                for idx, slot in enumerate(sym.slots):
                    clauses.append(
                        self.z3.Implies(idx < sym.length, self._scalar_bounds_z3(slot, vt.elem))
                    )
        return _z3_and(self.z3, clauses)

    def states_equal(self, s1: dict[str, Any], s2: dict[str, Any], var_subset: Optional[set[str]] = None) -> Any:
        names = sorted(var_subset) if var_subset is not None else list(self.checked.var_types.keys())
        clauses: list[Any] = []
        for vname in names:
            vt = self.checked.var_types[vname]
            a, b = s1[vname], s2[vname]
            if isinstance(vt, (RBool, RInt, REnum)):
                clauses.append(a == b)
            elif isinstance(vt, RSet):
                clauses.extend(a.bits[u] == b.bits[u] for u in a.universe)
            elif isinstance(vt, RList):
                clauses.append(a.length == b.length)
                for idx in range(vt.capacity):
                    clauses.append(
                        self.z3.Implies(idx < a.length, a.slots[idx] == b.slots[idx])
                    )
        return _z3_and(self.z3, clauses)

    def clamp_state_expr(self, state: dict[str, Any], concrete: dict[str, Any]) -> Any:
        clauses: list[Any] = []
        for vname, vt in self.checked.var_types.items():
            val = concrete[vname]
            sym = state[vname]
            if isinstance(vt, (RBool, RInt, REnum)):
                clauses.append(sym == self._scalar_lit_z3(val, vt))
            elif isinstance(vt, RSet):
                val_set = set(val)
                for u in sym.universe:
                    clauses.append(sym.bits[u] == self.z3.BoolVal(u in val_set))
            elif isinstance(vt, RList):
                vals = tuple(val)
                clauses.append(sym.length == len(vals))
                for idx, el in enumerate(vals):
                    clauses.append(sym.slots[idx] == self._scalar_lit_z3(el, vt.elem))
        return _z3_and(self.z3, clauses)

    def param_bounds_expr(self, act: CheckedAction, p_vars: dict[str, Any]) -> Any:
        clauses = [self._scalar_bounds_z3(p_vars[p.name], act.param_types[p.name]) for p in act.decl.params]
        return _z3_and(self.z3, clauses)

    def clamp_params_expr(self, act: CheckedAction, p_vars: dict[str, Any], concrete_params: dict[str, Any]) -> Any:
        clauses = [
            p_vars[p.name] == self._scalar_lit_z3(concrete_params[p.name], act.param_types[p.name])
            for p in act.decl.params
        ]
        return _z3_and(self.z3, clauses)

    # --- Expression evaluation ---

    def _set_size_z3(self, sval: Z3SetVal) -> Any:
        terms = [self.z3.If(sval.bits[u], 1, 0) for u in sval.universe]
        return self.z3.IntVal(0) if not terms else self.z3.Sum(terms)

    def _make_set_lit(self, elem_exprs: tuple[Expr, ...], state: dict[str, Any], params: dict[str, Any], expected_elem: Optional[RScalar] = None) -> Z3SetVal:
        if not elem_exprs:
            if expected_elem is None:
                raise VerifierError("Cannot realize untyped empty set literal without target context")
            univ = _scalar_universe(expected_elem)
            return Z3SetVal(
                elem_type=expected_elem,
                universe=univ,
                bits={u: self.z3.BoolVal(False) for u in univ},
            )
        elem_t = expected_elem or self._infer_scalar_type(elem_exprs[0], params)
        univ = _scalar_universe(elem_t)
        evals = [self.eval_expr(e, state, params) for e in elem_exprs]
        bits: dict[Any, Any] = {}
        for u in univ:
            u_z3 = self._scalar_lit_z3(u, elem_t)
            bits[u] = _z3_or(self.z3, [ev == u_z3 for ev in evals])
        return Z3SetVal(elem_type=elem_t, universe=univ, bits=bits)

    def _make_list_lit(self, elem_exprs: tuple[Expr, ...], state: dict[str, Any], params: dict[str, Any], expected_list: Optional[RList] = None) -> Z3ListVal:
        if expected_list is not None:
            elem_t = expected_list.elem
            cap = max(expected_list.capacity, len(elem_exprs))
        else:
            if not elem_exprs:
                raise VerifierError("Cannot realize untyped empty list literal without target context")
            elem_t = self._infer_scalar_type(elem_exprs[0], params)
            cap = len(elem_exprs)
        evals = [self.eval_expr(e, state, params) for e in elem_exprs]
        default_pad = self._scalar_lit_z3(_scalar_universe(elem_t)[0], elem_t)
        slots = tuple(evals[i] if i < len(evals) else default_pad for i in range(cap))
        return Z3ListVal(
            elem_type=elem_t,
            capacity=cap,
            length=self.z3.IntVal(len(evals)),
            slots=slots,
        )

    def _infer_scalar_type(self, expr: Expr, params: dict[str, Any]) -> RScalar:
        if isinstance(expr, BoolLit):
            return RBool()
        if isinstance(expr, IntLit):
            return RInt(expr.value, expr.value)
        if isinstance(expr, Ident):
            if expr.name in self.checked.enum_member_owner:
                dom = self.checked.enum_member_owner[expr.name]
                return REnum(dom, self.checked.domains[dom])
            if expr.name in self.checked.constants:
                v = self.checked.constants[expr.name]
                return RInt(v, v)
            if expr.name in self.checked.var_types:
                vt = self.checked.var_types[expr.name]
                if isinstance(vt, (RBool, RInt, REnum)):
                    return vt
            # Parameter lookup across actions
            for act in self.checked.actions.values():
                if expr.name in act.param_types and expr.name in params:
                    return act.param_types[expr.name]
        return RInt(0, 0)

    def _resolve_set_pair(self, left: Expr, right: Expr, state: dict[str, Any], params: dict[str, Any]) -> tuple[Z3SetVal, Z3SetVal]:
        l_empty = isinstance(left, SetLit) and len(left.elements) == 0
        r_empty = isinstance(right, SetLit) and len(right.elements) == 0
        if l_empty and not r_empty:
            rv = self.eval_expr(right, state, params)
            assert isinstance(rv, Z3SetVal)
            lv = self._make_set_lit((), state, params, expected_elem=rv.elem_type)
            return lv, rv
        if r_empty and not l_empty:
            lv = self.eval_expr(left, state, params)
            assert isinstance(lv, Z3SetVal)
            rv = self._make_set_lit((), state, params, expected_elem=lv.elem_type)
            return lv, rv
        lv = self.eval_expr(left, state, params)
        rv = self.eval_expr(right, state, params)
        assert isinstance(lv, Z3SetVal) and isinstance(rv, Z3SetVal)
        return lv, rv

    def _in_set(self, elem_z3: Any, sval: Z3SetVal) -> Any:
        # Quantifier-free finite membership: Or_{u in U} (elem == u /\ bits[u])
        return _z3_or(
            self.z3,
            [self.z3.And(elem_z3 == self._scalar_lit_z3(u, sval.elem_type), sval.bits[u]) for u in sval.universe],
        )

    def _in_list(self, elem_z3: Any, lval: Z3ListVal) -> Any:
        return _z3_or(
            self.z3,
            [self.z3.And(idx < lval.length, lval.slots[idx] == elem_z3) for idx in range(lval.capacity)],
        )

    def eval_expr(self, expr: Expr, state: dict[str, Any], params: dict[str, Any], expected_type: Optional[RType] = None) -> Any:
        z3 = self.z3
        if isinstance(expr, IntLit):
            return z3.IntVal(expr.value)
        if isinstance(expr, BoolLit):
            return z3.BoolVal(expr.value)
        if isinstance(expr, Ident):
            if expr.name in params:
                return params[expr.name]
            if expr.name in state:
                return state[expr.name]
            if expr.name in self.checked.constants:
                return z3.IntVal(self.checked.constants[expr.name])
            if expr.name in self.checked.enum_member_owner:
                dom = self.checked.enum_member_owner[expr.name]
                return z3.IntVal(self.enum_to_id[dom][expr.name])
            raise VerifierError(f"Unbound identifier '{expr.name}' during Z3 encoding")

        if isinstance(expr, SetLit):
            exp_elem = expected_type.elem if isinstance(expected_type, RSet) else None
            return self._make_set_lit(expr.elements, state, params, expected_elem=exp_elem)

        if isinstance(expr, ListLit):
            exp_list = expected_type if isinstance(expected_type, RList) else None
            return self._make_list_lit(expr.elements, state, params, expected_list=exp_list)

        if isinstance(expr, UnaryOp):
            v = self.eval_expr(expr.operand, state, params)
            return z3.Not(v) if expr.op == "not" else -v

        if isinstance(expr, SizeCall):
            if isinstance(expr.arg, (SetLit, ListLit)) and len(expr.arg.elements) == 0:
                return z3.IntVal(0)
            v = self.eval_expr(expr.arg, state, params)
            if isinstance(v, Z3SetVal):
                return self._set_size_z3(v)
            if isinstance(v, Z3ListVal):
                return v.length
            raise VerifierError(f"size(...) applied to non-collection {type(v)}")

        if isinstance(expr, BinaryOp):
            op = expr.op
            if op == "and":
                return z3.And(self.eval_expr(expr.left, state, params), self.eval_expr(expr.right, state, params))
            if op == "or":
                return z3.Or(self.eval_expr(expr.left, state, params), self.eval_expr(expr.right, state, params))
            if op == "=>":
                return z3.Implies(self.eval_expr(expr.left, state, params), self.eval_expr(expr.right, state, params))

            if op in ("union", "intersect"):
                lv, rv = self._resolve_set_pair(expr.left, expr.right, state, params)
                comb = z3.Or if op == "union" else z3.And
                return Z3SetVal(
                    elem_type=lv.elem_type,
                    universe=lv.universe,
                    bits={u: comb(lv.bits[u], rv.bits[u]) for u in lv.universe},
                )

            if op == "-":
                # Distinguish integer subtraction vs set difference
                is_set = isinstance(expected_type, RSet) or (
                    isinstance(expr.left, SetLit)
                    or isinstance(expr.right, SetLit)
                    or (isinstance(expr.left, Ident) and isinstance(self.checked.var_types.get(expr.left.name), RSet))
                    or (isinstance(expr.left, BinaryOp) and expr.left.op in ("union", "intersect"))
                )
                if is_set:
                    lv, rv = self._resolve_set_pair(expr.left, expr.right, state, params)
                    return Z3SetVal(
                        elem_type=lv.elem_type,
                        universe=lv.universe,
                        bits={u: z3.And(lv.bits[u], z3.Not(rv.bits[u])) for u in lv.universe},
                    )
                return self.eval_expr(expr.left, state, params) - self.eval_expr(expr.right, state, params)

            if op == "+":
                return self.eval_expr(expr.left, state, params) + self.eval_expr(expr.right, state, params)
            if op == "*":
                return self.eval_expr(expr.left, state, params) * self.eval_expr(expr.right, state, params)
            if op == "/":
                return self.eval_expr(expr.left, state, params) / self.eval_expr(expr.right, state, params)
            if op == "%":
                return self.eval_expr(expr.left, state, params) % self.eval_expr(expr.right, state, params)

            if op == "<":
                return self.eval_expr(expr.left, state, params) < self.eval_expr(expr.right, state, params)
            if op == "<=":
                return self.eval_expr(expr.left, state, params) <= self.eval_expr(expr.right, state, params)
            if op == ">":
                return self.eval_expr(expr.left, state, params) > self.eval_expr(expr.right, state, params)
            if op == ">=":
                return self.eval_expr(expr.left, state, params) >= self.eval_expr(expr.right, state, params)

            if op in ("==", "!="):
                eq_z3 = self._eval_equality(expr.left, expr.right, state, params)
                return eq_z3 if op == "==" else z3.Not(eq_z3)

            if op in ("in", "not_in"):
                if isinstance(expr.right, (SetLit, ListLit)) and len(expr.right.elements) == 0:
                    return z3.BoolVal(op == "not_in")
                lv = self.eval_expr(expr.left, state, params)
                rv = self.eval_expr(expr.right, state, params)
                mem = self._in_set(lv, rv) if isinstance(rv, Z3SetVal) else self._in_list(lv, rv)
                return mem if op == "in" else z3.Not(mem)

            if op == "subseteq":
                lv, rv = self._resolve_set_pair(expr.left, expr.right, state, params)
                return _z3_and(z3, [z3.Implies(lv.bits[u], rv.bits[u]) for u in lv.universe])

        raise VerifierError(f"Unsupported expression during Z3 encoding: {expr}")

    def _eval_equality(self, left: Expr, right: Expr, state: dict[str, Any], params: dict[str, Any]) -> Any:
        z3 = self.z3
        # Handle empty set/list literal on either side
        if isinstance(left, SetLit) and len(left.elements) == 0:
            rv = self.eval_expr(right, state, params)
            assert isinstance(rv, Z3SetVal)
            return _z3_and(z3, [z3.Not(rv.bits[u]) for u in rv.universe])
        if isinstance(right, SetLit) and len(right.elements) == 0:
            lv = self.eval_expr(left, state, params)
            assert isinstance(lv, Z3SetVal)
            return _z3_and(z3, [z3.Not(lv.bits[u]) for u in lv.universe])
        if isinstance(left, ListLit) and len(left.elements) == 0:
            rv = self.eval_expr(right, state, params)
            assert isinstance(rv, Z3ListVal)
            return rv.length == 0
        if isinstance(right, ListLit) and len(right.elements) == 0:
            lv = self.eval_expr(left, state, params)
            assert isinstance(lv, Z3ListVal)
            return lv.length == 0

        lv = self.eval_expr(left, state, params)
        rv = self.eval_expr(right, state, params)
        if isinstance(lv, Z3SetVal) and isinstance(rv, Z3SetVal):
            return _z3_and(z3, [lv.bits[u] == rv.bits[u] for u in lv.universe])
        if isinstance(lv, Z3ListVal) and isinstance(rv, Z3ListVal):
            cap = min(lv.capacity, rv.capacity)
            clauses = [lv.length == rv.length]
            for i in range(cap):
                clauses.append(z3.Implies(i < lv.length, lv.slots[i] == rv.slots[i]))
            return _z3_and(z3, clauses)
        return lv == rv

    # --- Action transitions (Eq. 1-3) & Proposition 1 ENABLED ---

    def single_assignment_expr(
        self,
        assign: Assignment,
        s_pre: dict[str, Any],
        s_post: dict[str, Any],
        p_vars: dict[str, Any],
    ) -> Any:
        target_t = self.checked.var_types[assign.target]
        target_post = s_post[assign.target]
        if assign.is_any_in:
            set_val = self.eval_expr(assign.value, s_pre, p_vars, expected_type=RSet(target_t, len(_scalar_universe(target_t))))  # type: ignore[arg-type]
            assert isinstance(set_val, Z3SetVal)
            return self._in_set(target_post, set_val)

        rhs = self.eval_expr(assign.value, s_pre, p_vars, expected_type=target_t)
        if isinstance(target_t, RSet):
            assert isinstance(rhs, Z3SetVal)
            return _z3_and(self.z3, [target_post.bits[u] == rhs.bits[u] for u in target_post.universe])
        if isinstance(target_t, RList):
            assert isinstance(rhs, Z3ListVal)
            clauses = [target_post.length == rhs.length]
            for idx in range(target_t.capacity):
                if idx < rhs.capacity:
                    clauses.append(self.z3.Implies(idx < target_post.length, target_post.slots[idx] == rhs.slots[idx]))
            return _z3_and(self.z3, clauses)
        return target_post == rhs

    def action_guards_expr(self, act: CheckedAction, s_pre: dict[str, Any], p_vars: dict[str, Any]) -> Any:
        return _z3_and(self.z3, [self.eval_expr(r.expr, s_pre, p_vars) for r in act.decl.requires])

    def action_updates_expr(
        self,
        act: CheckedAction,
        s_pre: dict[str, Any],
        s_post: dict[str, Any],
        p_vars: dict[str, Any],
    ) -> Any:
        return _z3_and(
            self.z3,
            [self.single_assignment_expr(a, s_pre, s_post, p_vars) for a in act.decl.mutates],
        )

    def action_frame_expr(self, act: CheckedAction, s_pre: dict[str, Any], s_post: dict[str, Any]) -> Any:
        return self.states_equal(s_pre, s_post, set(act.frame_vars))

    def step_transition(
        self,
        step_idx: int,
        s_pre: dict[str, Any],
        s_post: dict[str, Any],
        enforce_post_typeok: bool = False,
    ) -> tuple[Any, Any, dict[str, dict[str, Any]]]:
        """Encode Next(s_i, s_{i+1}) with explicit step action-choice variable."""
        z3 = self.z3
        act_choice = z3.Int(f"act_{step_idx}")
        step_params: dict[str, dict[str, Any]] = {}

        # -1 denotes implicit stuttering step
        disjuncts: list[Any] = [
            z3.And(act_choice == -1, self.states_equal(s_pre, s_post))
        ]
        for a_idx, aname in enumerate(self.action_names):
            act = self.checked.actions[aname]
            p_vars = self.make_action_params(f"s{step_idx}", act)
            step_params[aname] = p_vars
            parts = [
                act_choice == a_idx,
                self.param_bounds_expr(act, p_vars),
                self.action_guards_expr(act, s_pre, p_vars),
                self.action_updates_expr(act, s_pre, s_post, p_vars),
                self.action_frame_expr(act, s_pre, s_post),
            ]
            if enforce_post_typeok:
                parts.append(self.typeok_expr(s_post))
            disjuncts.append(_z3_and(z3, parts))

        return _z3_or(z3, disjuncts), act_choice, step_params

    def enabled_expr(self, act: CheckedAction, s_pre: dict[str, Any], tag: str) -> Any:
        """Proposition 1: Quantifier-free ENABLED(A_j)(s) over finite parameter domains."""
        z3 = self.z3

        def _body(p_map: dict[str, Any]) -> Any:
            clauses: list[Any] = [self.action_guards_expr(act, s_pre, p_map)]
            # Type/bound feasibility B_j(s, p) for every mutated variable
            for assign in act.decl.mutates:
                target_t = self.checked.var_types[assign.target]
                if assign.is_any_in:
                    set_val = self.eval_expr(assign.value, s_pre, p_map, expected_type=RSet(target_t, len(_scalar_universe(target_t))))  # type: ignore[arg-type]
                    assert isinstance(set_val, Z3SetVal)
                    # Non-empty set containing at least one value within target's bounds
                    clauses.append(_z3_or(z3, [set_val.bits[u] for u in set_val.universe]))
                else:
                    rhs = self.eval_expr(assign.value, s_pre, p_map, expected_type=target_t)
                    if isinstance(target_t, RInt):
                        clauses.append(z3.And(rhs >= target_t.low, rhs <= target_t.high))
                    elif isinstance(target_t, REnum):
                        clauses.append(z3.And(rhs >= 0, rhs < len(target_t.members)))
                    elif isinstance(target_t, RSet):
                        assert isinstance(rhs, Z3SetVal)
                        clauses.append(self._set_size_z3(rhs) <= target_t.capacity)
                    elif isinstance(target_t, RList):
                        assert isinstance(rhs, Z3ListVal)
                        clauses.append(z3.And(rhs.length >= 0, rhs.length <= target_t.capacity))
            return _z3_and(z3, clauses)

        if not act.decl.params:
            return _body({})

        # Partition parameters into small finite-enumerable domains vs large integer ranges
        small_params: list[tuple[str, RScalar, tuple[Any, ...]]] = []
        large_params: list[tuple[str, RScalar]] = []
        enum_product = 1
        for p in act.decl.params:
            pt = act.param_types[p.name]
            card = 2 if isinstance(pt, RBool) else (len(pt.members) if isinstance(pt, REnum) else pt.high - pt.low + 1)
            if card <= MAX_ENUM_PARAMS and enum_product * card <= MAX_ENUM_PARAMS:
                small_params.append((p.name, pt, _scalar_universe(pt)))
                enum_product *= card
            else:
                large_params.append((p.name, pt))

        if not large_params:
            # Pure Proposition 1 finite quantifier-free disjunction
            disj: list[Any] = []
            combos = itertools.product(*(u for _, _, u in small_params))
            for combo in combos:
                p_map = {
                    name: self._scalar_lit_z3(val, pt)
                    for (name, pt, _), val in zip(small_params, combo)
                }
                disj.append(_body(p_map))
            return _z3_or(z3, disj)

        # Eliminate large linear integer parameter domains via Z3 quantifier elimination (QE)
        disj = []
        combos = itertools.product(*(u for _, _, u in small_params)) if small_params else [()]
        for c_idx, combo in enumerate(combos):
            p_map: dict[str, Any] = {
                name: self._scalar_lit_z3(val, pt)
                for (name, pt, _), val in zip(small_params, combo)
            }
            q_vars: list[Any] = []
            q_bounds: list[Any] = []
            for lname, lpt in large_params:
                qv = self._make_scalar_var(f"en_{tag}_{act.decl.name}_{c_idx}_{lname}", lpt)
                p_map[lname] = qv
                q_vars.append(qv)
                q_bounds.append(self._scalar_bounds_z3(qv, lpt))
            exists_expr = z3.Exists(q_vars, _z3_and(z3, q_bounds + [_body(p_map)]))
            try:
                g = z3.Goal()
                g.add(exists_expr)
                qe_res = z3.Tactic("qe")(g)
                disj.append(qe_res.as_expr())
            except Exception:
                disj.append(exists_expr)
        return _z3_or(z3, disj)

    # --- Model decoding ---

    def decode_state(self, model: Any, state: dict[str, Any]) -> dict[str, Any]:
        z3 = self.z3
        out: dict[str, Any] = {}
        for vname, vt in self.checked.var_types.items():
            sym = state[vname]
            if isinstance(vt, RBool):
                out[vname] = z3.is_true(model.evaluate(sym, model_completion=True))
            elif isinstance(vt, RInt):
                out[vname] = model.evaluate(sym, model_completion=True).as_long()
            elif isinstance(vt, REnum):
                idx = model.evaluate(sym, model_completion=True).as_long()
                out[vname] = self.id_to_enum[vt.name].get(idx, f"<invalid:{idx}>")
            elif isinstance(vt, RSet):
                members = [
                    u for u in sym.universe if z3.is_true(model.evaluate(sym.bits[u], model_completion=True))
                ]
                out[vname] = frozenset(members)
            elif isinstance(vt, RList):
                length = model.evaluate(sym.length, model_completion=True).as_long()
                items = []
                for idx in range(max(0, min(length, vt.capacity))):
                    s_val = model.evaluate(sym.slots[idx], model_completion=True)
                    if isinstance(vt.elem, RBool):
                        items.append(z3.is_true(s_val))
                    elif isinstance(vt.elem, RInt):
                        items.append(s_val.as_long())
                    elif isinstance(vt.elem, REnum):
                        items.append(self.id_to_enum[vt.elem.name].get(s_val.as_long(), "?"))
                out[vname] = tuple(items)
        return out

    def decode_params(self, model: Any, act: CheckedAction, p_vars: dict[str, Any]) -> dict[str, Any]:
        z3 = self.z3
        out: dict[str, Any] = {}
        for p in act.decl.params:
            pt = act.param_types[p.name]
            val = model.evaluate(p_vars[p.name], model_completion=True)
            if isinstance(pt, RBool):
                out[p.name] = z3.is_true(val)
            elif isinstance(pt, RInt):
                out[p.name] = val.as_long()
            elif isinstance(pt, REnum):
                out[p.name] = self.id_to_enum[pt.name].get(val.as_long(), "?")
        return out

    def extract_trace(
        self,
        model: Any,
        states: list[dict[str, Any]],
        act_choices: list[Any],
        all_step_params: list[dict[str, dict[str, Any]]],
        max_step: int,
    ) -> tuple[TraceStep, ...]:
        steps: list[TraceStep] = [TraceStep(index=0, state=self.decode_state(model, states[0]))]
        for i in range(max_step):
            a_idx = model.evaluate(act_choices[i], model_completion=True).as_long()
            if a_idx == -1:
                aname = "<stutter>"
                params: dict[str, Any] = {}
            else:
                aname = self.action_names[a_idx]
                params = self.decode_params(model, self.checked.actions[aname], all_step_params[i][aname])
            steps.append(
                TraceStep(
                    index=i + 1,
                    state=self.decode_state(model, states[i + 1]),
                    action=aname,
                    params=params,
                )
            )
        return tuple(steps)


# --- Bounded Model Checking & Anti-Vacuity Verification Engine ---


def _check_safety_bmc(
    encoder: Z3Encoder,
    k: int,
    prop_expr_ast: Optional[Expr],
    prop_str: str,
    prop_line: int,
    temporal: str,
    negate_prop: bool = False,
    compute_mcs: bool = True,
) -> PropertyResult:
    """Iterative-deepening BMC over steps 0..k for shortest counterexample."""
    z3 = encoder.z3
    t0 = time.perf_counter()

    solver = z3.Solver()
    states: list[dict[str, Any]] = [encoder.make_state("st0")]
    act_choices: list[Any] = []
    all_step_params: list[dict[str, dict[str, Any]]] = []
    solver.add(encoder.init_expr(states[0]))

    def _bad_at(st: dict[str, Any]) -> Any:
        if prop_expr_ast is None:
            return z3.Not(encoder.typeok_expr(st))
        p_z3 = encoder.eval_expr(prop_expr_ast, st, {})
        return p_z3 if negate_prop else z3.Not(p_z3)

    for step in range(k + 1):
        if step > 0:
            s_next = encoder.make_state(f"st{step}")
            trans, a_choice, s_params = encoder.step_transition(
                step - 1, states[-1], s_next, enforce_post_typeok=False
            )
            solver.add(trans)
            states.append(s_next)
            act_choices.append(a_choice)
            all_step_params.append(s_params)

        solver.push()
        solver.add(_bad_at(states[step]))
        res = solver.check()
        if res == z3.sat:
            model = solver.model()
            trace = encoder.extract_trace(model, states, act_choices, all_step_params, step)
            solver.pop()
            mcs_items: tuple[MCSItem, ...] = ()
            if compute_mcs:
                prev_st = trace[step - 1].state if step > 0 else trace[0].state
                mcs_items = tuple(
                    extract_mode2_mcs(
                        encoder=encoder,
                        failing_step=trace[step],
                        prev_state=prev_st,
                        prop_expr_ast=prop_expr_ast,
                        prop_str=prop_str,
                        prop_line=prop_line,
                        negate_prop=negate_prop,
                    )
                )
            record = ITFRepairRecord(
                verdict="FAIL",
                regime="mode2_safety_clamping",
                property_str=prop_str,
                property_line=prop_line,
                vars_order=tuple(encoder.checked.var_types.keys()),
                trace=trace,
                mcs=mcs_items,
            )
            return PropertyResult(
                property_str=prop_str,
                line=prop_line,
                temporal=temporal,
                status="VIOLATED",
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                repair_record=record,
            )
        if res == z3.unknown:
            solver.pop()
            return PropertyResult(
                property_str=prop_str,
                line=prop_line,
                temporal=temporal,
                status="UNKNOWN",
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            )
        solver.pop()

    return PropertyResult(
        property_str=prop_str,
        line=prop_line,
        temporal=temporal,
        status="PROVED",
        elapsed_ms=(time.perf_counter() - t0) * 1000.0,
    )


def _check_liveness_lasso(encoder: Z3Encoder, k: int, prop: PropertyDecl) -> PropertyResult:
    """Bounded (k, l)-lasso liveness verification with Proposition 1 fairness (Eq. 6)."""
    z3 = encoder.z3
    t0 = time.perf_counter()
    prop_str = format_property(prop)

    if k < 1:
        return PropertyResult(prop_str, prop.span.line, prop.temporal, "PROVED", 0.0)

    solver = z3.Solver()
    states = [encoder.make_state(f"lv{i}") for i in range(k + 1)]
    act_choices: list[Any] = []
    all_step_params: list[dict[str, dict[str, Any]]] = []

    solver.add(encoder.init_expr(states[0]))
    for i in range(k):
        trans, a_choice, s_params = encoder.step_transition(
            i, states[i], states[i + 1], enforce_post_typeok=True
        )
        solver.add(trans)
        act_choices.append(a_choice)
        all_step_params.append(s_params)

    # Precompute Q(s_i), ENABLED(A)(s_i), and Taken(A)(s_i, s_{i+1}) across steps
    q_at = [encoder.eval_expr(prop.expr, states[i], {}) for i in range(k + 1)]

    wf_actions = [
        (idx, encoder.checked.actions[name])
        for idx, name in enumerate(encoder.action_names)
        if "@fair_weak" in encoder.checked.actions[name].decl.decorators
    ]
    sf_actions = [
        (idx, encoder.checked.actions[name])
        for idx, name in enumerate(encoder.action_names)
        if "@fair_strong" in encoder.checked.actions[name].decl.decorators
    ]

    enabled_cache: dict[tuple[str, int], Any] = {}
    taken_cache: dict[tuple[str, int], Any] = {}
    for a_idx, act in wf_actions + sf_actions:
        aname = act.decl.name
        for i in range(k):
            enabled_cache[(aname, i)] = encoder.enabled_expr(act, states[i], f"step{i}")
            # TLA+ <A>_vars: action A fires AND changes state (non-stuttering)
            taken_cache[(aname, i)] = z3.And(
                act_choices[i] == a_idx,
                z3.Not(encoder.states_equal(states[i], states[i + 1])),
            )

    # Search lasso loop-back l in 0..k-1
    for l in range(k):
        solver.push()
        # Loop-back s_k == s_l
        solver.add(encoder.states_equal(states[k], states[l]))

        # Violation of temporal property on lasso
        if prop.temporal == "always eventually":
            # Counterexample: []<>Q violated => <>[]~Q => ~Q on entire loop l..k
            solver.add(_z3_and(z3, [z3.Not(q_at[i]) for i in range(l, k + 1)]))
        elif prop.temporal == "eventually":
            # Counterexample: <>Q violated => []~Q => ~Q on 0..k
            solver.add(_z3_and(z3, [z3.Not(q_at[i]) for i in range(0, k + 1)]))
        elif prop.temporal == "eventually always":
            # Counterexample: <>[]Q violated => []<>~Q => ~Q at least once on loop l..k
            solver.add(_z3_or(z3, [z3.Not(q_at[i]) for i in range(l, k + 1)]))

        # Weak fairness along loop l..k-1
        for _, act in wf_actions:
            aname = act.decl.name
            cont_enabled = _z3_and(z3, [enabled_cache[(aname, i)] for i in range(l, k)])
            taken_once = _z3_or(z3, [taken_cache[(aname, i)] for i in range(l, k)])
            solver.add(z3.Implies(cont_enabled, taken_once))

        # Strong fairness along loop l..k-1
        for _, act in sf_actions:
            aname = act.decl.name
            ever_enabled = _z3_or(z3, [enabled_cache[(aname, i)] for i in range(l, k)])
            taken_once = _z3_or(z3, [taken_cache[(aname, i)] for i in range(l, k)])
            solver.add(z3.Implies(ever_enabled, taken_once))

        res = solver.check()
        if res == z3.sat:
            model = solver.model()
            trace = encoder.extract_trace(model, states, act_choices, all_step_params, k)
            solver.pop()
            mcs = (
                MCSItem(
                    line=prop.span.line,
                    kind="property",
                    action="<lasso>",
                    clause=prop_str,
                    diagnosis=(
                        f"Liveness property '{prop_str}' (line {prop.span.line}) failed with a "
                        f"fair ({k}, {l})-lasso counterexample looping from step {l} to {k}. "
                        "Check missing @fair_weak/@fair_strong decorators or blocked progress guards."
                    ),
                ),
            )
            record = ITFRepairRecord(
                verdict="FAIL",
                regime="liveness_lasso",
                property_str=prop_str,
                property_line=prop.span.line,
                vars_order=tuple(encoder.checked.var_types.keys()),
                trace=trace,
                mcs=mcs,
                lasso_loop_start=l,
            )
            return PropertyResult(
                property_str=prop_str,
                line=prop.span.line,
                temporal=prop.temporal,
                status="VIOLATED",
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
                repair_record=record,
            )
        if res == z3.unknown:
            solver.pop()
            return PropertyResult(
                property_str=prop_str,
                line=prop.span.line,
                temporal=prop.temporal,
                status="UNKNOWN",
                elapsed_ms=(time.perf_counter() - t0) * 1000.0,
            )
        solver.pop()

    return PropertyResult(
        property_str=prop_str,
        line=prop.span.line,
        temporal=prop.temporal,
        status="PROVED",
        elapsed_ms=(time.perf_counter() - t0) * 1000.0,
    )


def _check_action_reachability(encoder: Z3Encoder, k: int) -> tuple[list[str], list[ITFRepairRecord]]:
    """§4.4.1 Action Reachability Witness: every action must fire in some prefix <= k."""
    z3 = encoder.z3
    unreachable: list[str] = []
    records: list[ITFRepairRecord] = []

    if k < 1:
        return unreachable, records

    solver = z3.Solver()
    states = [encoder.make_state(f"rc{i}") for i in range(k + 1)]
    act_choices: list[Any] = []
    solver.add(encoder.init_expr(states[0]))
    for i in range(k):
        trans, a_choice, _ = encoder.step_transition(i, states[i], states[i + 1], enforce_post_typeok=True)
        solver.add(trans)
        act_choices.append(a_choice)

    for a_idx, aname in enumerate(encoder.action_names):
        solver.push()
        solver.add(_z3_or(z3, [act_choices[i] == a_idx for i in range(k)]))
        res = solver.check()
        solver.pop()
        if res != z3.sat:
            unreachable.append(aname)
            act = encoder.checked.actions[aname]
            mcs_items = tuple(extract_mode1_mcs(encoder, aname))
            records.append(
                ITFRepairRecord(
                    verdict="FAIL",
                    regime="mode1_overconstrained",
                    property_str=f"REACHABLE({aname})",
                    property_line=act.decl.span.line,
                    vars_order=tuple(encoder.checked.var_types.keys()),
                    trace=(),
                    mcs=mcs_items,
                )
            )
    return unreachable, records


def _collect_expr_vars(expr: Expr, var_names: set[str]) -> set[str]:
    if isinstance(expr, Ident):
        return {expr.name} if expr.name in var_names else set()
    if isinstance(expr, UnaryOp):
        return _collect_expr_vars(expr.operand, var_names)
    if isinstance(expr, SizeCall):
        return _collect_expr_vars(expr.arg, var_names)
    if isinstance(expr, BinaryOp):
        return _collect_expr_vars(expr.left, var_names) | _collect_expr_vars(expr.right, var_names)
    if isinstance(expr, (SetLit, ListLit)):
        out: set[str] = set()
        for el in expr.elements:
            out |= _collect_expr_vars(el, var_names)
        return out
    return set()


def _tighten_relational_mutants(expr: Expr) -> list[tuple[str, Expr]]:
    """Generate non-trivial relational tightening mutants for §4.4 anti-vacuity."""
    mutants: list[tuple[str, Expr]] = []
    if isinstance(expr, BinaryOp):
        tight_map = {
            ">=": ">",
            "<=": "<",
            "subseteq": "==",
        }
        if expr.op in tight_map:
            new_op = tight_map[expr.op]
            mutants.append(
                (
                    f"tighten '{expr.op}' -> '{new_op}'",
                    BinaryOp(op=new_op, left=expr.left, right=expr.right, span=expr.span),
                )
            )
        for desc, ml in _tighten_relational_mutants(expr.left):
            mutants.append((desc, BinaryOp(op=expr.op, left=ml, right=expr.right, span=expr.span)))
        for desc, mr in _tighten_relational_mutants(expr.right):
            mutants.append((desc, BinaryOp(op=expr.op, left=expr.left, right=mr, span=expr.span)))
    return mutants


def _drop_guard_spec(spec: Spec, action_name: str, req_idx: int) -> Spec:
    new_actions: list[ActionDecl] = []
    for act in spec.actions:
        if act.name == action_name:
            new_reqs = tuple(r for i, r in enumerate(act.requires) if i != req_idx)
            new_actions.append(
                ActionDecl(
                    name=act.name,
                    decorators=act.decorators,
                    params=act.params,
                    requires=new_reqs,
                    mutates=act.mutates,
                    span=act.span,
                )
            )
        else:
            new_actions.append(act)
    return Spec(schema=spec.schema, properties=spec.properties, actions=tuple(new_actions), span=spec.span)


def _check_mutation_guard(encoder: Z3Encoder, k: int) -> list[MutationGuardResult]:
    """§4.4 Anti-Vacuity Mutation Guard for all safety invariants."""
    z3 = encoder.z3
    results: list[MutationGuardResult] = []
    all_var_names = set(encoder.checked.var_types.keys())

    for prop in encoder.checked.spec.properties:
        if prop.temporal not in ("always", "never"):
            continue
        prop_str = format_property(prop)
        neg = prop.temporal == "never"

        # Step 1: Reject pure logical tautologies (Not(P(s)) UNSAT over unconstrained state s)
        taut_solver = z3.Solver()
        s_free = encoder.make_state("taut")
        p_free = encoder.eval_expr(prop.expr, s_free, {})
        taut_solver.add(p_free if neg else z3.Not(p_free))
        if taut_solver.check() == z3.unsat:
            results.append(
                MutationGuardResult(
                    property_str=prop_str,
                    line=prop.span.line,
                    passed=False,
                    reason="VACUOUS: property holds identically across the entire finite type universe (pure tautology or bound >= domain size), independent of protocol actions",
                )
            )
            continue

        # Step 2: Guard-drop mutants on actions that mutate variables referenced by P
        ref_vars = _collect_expr_vars(prop.expr, all_var_names)
        killed_by: Optional[str] = None
        for aname, act in encoder.checked.actions.items():
            if not (act.write_set & ref_vars):
                continue
            for r_idx, req in enumerate(act.decl.requires):
                mut_spec = _drop_guard_spec(encoder.checked.spec, aname, r_idx)
                mut_enc = Z3Encoder(check(mut_spec))
                r = _check_safety_bmc(
                    mut_enc,
                    k=k,
                    prop_expr_ast=prop.expr,
                    prop_str=prop_str,
                    prop_line=prop.span.line,
                    temporal=prop.temporal,
                    negate_prop=neg,
                    compute_mcs=False,
                )
                if r.status == "VIOLATED":
                    killed_by = f"drop require({pretty_expr(req.expr)}) in '{aname}'"
                    break
            if killed_by:
                break

        # Step 3: Relational tightening mutants (e.g. <= -> < for capacity bounds)
        if not killed_by:
            for desc, mut_expr in _tighten_relational_mutants(prop.expr):
                r = _check_safety_bmc(
                    encoder,
                    k=k,
                    prop_expr_ast=mut_expr,
                    prop_str=prop_str,
                    prop_line=prop.span.line,
                    temporal=prop.temporal,
                    negate_prop=neg,
                    compute_mcs=False,
                )
                if r.status == "VIOLATED":
                    killed_by = desc
                    break

        if killed_by:
            results.append(
                MutationGuardResult(
                    property_str=prop_str,
                    line=prop.span.line,
                    passed=True,
                    reason="Non-vacuous (killed mutant)",
                    killing_mutant=killed_by,
                )
            )
        else:
            results.append(
                MutationGuardResult(
                    property_str=prop_str,
                    line=prop.span.line,
                    passed=False,
                    reason=(
                        "VACUOUS WARNING: no guard-drop or relational-tightening mutant produced "
                        f"a counterexample within horizon k={k}"
                    ),
                )
            )
    return results


def verify_spec(
    checked: CheckedSpec,
    k: int = 6,
    run_mutation_guard: bool = True,
) -> VerificationReport:
    """Run full QF-SMT BMC (TypeOK + Safety + Lasso Liveness) + §4.4 Mutation Guard."""
    t_start = time.perf_counter()
    encoder = Z3Encoder(checked)

    # 1. Built-in TypeOK boundedness verification
    typeok_res = _check_safety_bmc(
        encoder,
        k=k,
        prop_expr_ast=None,
        prop_str="TypeOK (all declared finite bounds)",
        prop_line=checked.spec.schema.span.line,
        temporal="always",
        negate_prop=False,
        compute_mcs=True,
    )

    # 2. User safety and liveness properties
    prop_results: list[PropertyResult] = []
    for prop in checked.spec.properties:
        if prop.temporal in ("always", "never"):
            prop_results.append(
                _check_safety_bmc(
                    encoder,
                    k=k,
                    prop_expr_ast=prop.expr,
                    prop_str=format_property(prop),
                    prop_line=prop.span.line,
                    temporal=prop.temporal,
                    negate_prop=(prop.temporal == "never"),
                    compute_mcs=True,
                )
            )
        else:
            prop_results.append(_check_liveness_lasso(encoder, k=k, prop=prop))

    # 3. §4.4 Action reachability & anti-vacuity mutation guard
    unreachable: list[str] = []
    dead_records: list[ITFRepairRecord] = []
    mut_results: list[MutationGuardResult] = []
    if run_mutation_guard:
        unreachable, dead_records = _check_action_reachability(encoder, k=k)
        mut_results = _check_mutation_guard(encoder, k=k)

    all_ok = (
        typeok_res.status == "PROVED"
        and all(r.status == "PROVED" for r in prop_results)
        and not unreachable
        and all(m.passed for m in mut_results)
    )

    return VerificationReport(
        k=k,
        passed=all_ok,
        typeok_result=typeok_res,
        property_results=tuple(prop_results),
        unreachable_actions=tuple(unreachable),
        dead_action_records=tuple(dead_records),
        mutation_results=tuple(mut_results),
        total_elapsed_ms=(time.perf_counter() - t_start) * 1000.0,
    )
