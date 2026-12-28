"""Static type, finite-bound, init, and read/write-set checker for TLA-J v1.0."""

from __future__ import annotations

import math
from dataclasses import dataclass, field
from typing import Any, Optional, Union

from .ast import (
    ActionDecl,
    BinaryOp,
    BoolLit,
    BoolType,
    BoundVal,
    DomainRef,
    EnumType,
    Expr,
    Ident,
    IntLit,
    IntType,
    ListLit,
    ListType,
    SetLit,
    SetType,
    SizeCall,
    Span,
    Spec,
    TypeAST,
    UnaryOp,
)


@dataclass(frozen=True)
class RBool:
    pass


@dataclass(frozen=True)
class RInt:
    low: int
    high: int


@dataclass(frozen=True)
class REnum:
    name: str
    members: tuple[str, ...]


@dataclass(frozen=True)
class RSet:
    elem: RScalar
    capacity: int


@dataclass(frozen=True)
class RList:
    elem: RScalar
    capacity: int


@dataclass(frozen=True)
class REmptySet:
    pass


@dataclass(frozen=True)
class REmptyList:
    pass


RScalar = Union[RBool, RInt, REnum]
RType = Union[RScalar, RSet, RList, REmptySet, REmptyList]

LIVENESS_OPS: frozenset[str] = frozenset(
    {"eventually", "eventually always", "always eventually"}
)


class CheckError(Exception):
    def __init__(self, errors: list[str]) -> None:
        self.errors = errors
        super().__init__("\n".join(errors))


@dataclass(frozen=True)
class CheckWarning:
    message: str
    span: Span

    def __str__(self) -> str:
        return f"[warn {self.span}] {self.message}"


@dataclass(frozen=True)
class CheckedAction:
    decl: ActionDecl
    param_types: dict[str, RScalar]
    read_set: frozenset[str]
    write_set: frozenset[str]
    frame_vars: frozenset[str]


@dataclass(frozen=True)
class CheckedSpec:
    spec: Spec
    constants: dict[str, int]
    domains: dict[str, tuple[str, ...]]
    enum_member_owner: dict[str, str]
    var_types: dict[str, RType]
    init_values: dict[str, Any]
    actions: dict[str, CheckedAction]
    warnings: tuple[CheckWarning, ...] = field(default_factory=tuple)

    def total_state_space(self) -> int:
        """Exact Cartesian-product upper bound (Theorem 1)."""
        total = 1
        for t in self.var_types.values():
            total *= _type_cardinality(t)
        return total


def _type_cardinality(t: RType) -> int:
    if isinstance(t, RBool):
        return 2
    if isinstance(t, RInt):
        return t.high - t.low + 1
    if isinstance(t, REnum):
        return len(t.members)
    if isinstance(t, RSet):
        u = _type_cardinality(t.elem)
        return sum(math.comb(u, k) for k in range(min(t.capacity, u) + 1))
    if isinstance(t, RList):
        u = _type_cardinality(t.elem)
        return sum(u**k for k in range(t.capacity + 1))
    raise TypeError(f"Unexpected resolved type for cardinality: {t}")


def _same_scalar_base(a: RScalar, b: RScalar) -> bool:
    if isinstance(a, RBool) and isinstance(b, RBool):
        return True
    if isinstance(a, RInt) and isinstance(b, RInt):
        return True
    if isinstance(a, REnum) and isinstance(b, REnum):
        return a.name == b.name
    return False


def _types_compatible(a: RType, b: RType) -> bool:
    if isinstance(a, REmptySet):
        return isinstance(b, RSet)
    if isinstance(b, REmptySet):
        return isinstance(a, RSet)
    if isinstance(a, REmptyList):
        return isinstance(b, RList)
    if isinstance(b, REmptyList):
        return isinstance(a, RList)
    if isinstance(a, RSet) and isinstance(b, RSet):
        return _same_scalar_base(a.elem, b.elem)
    if isinstance(a, RList) and isinstance(b, RList):
        return _same_scalar_base(a.elem, b.elem)
    if isinstance(a, (RBool, RInt, REnum)) and isinstance(b, (RBool, RInt, REnum)):
        return _same_scalar_base(a, b)
    return False


def _fmt_type(t: RType) -> str:
    if isinstance(t, RBool):
        return "bool"
    if isinstance(t, RInt):
        return f"int[{t.low}, {t.high}]"
    if isinstance(t, REnum):
        return t.name
    if isinstance(t, RSet):
        return f"set[{_fmt_type(t.elem)}, {t.capacity}]"
    if isinstance(t, RList):
        return f"list[{_fmt_type(t.elem)}, {t.capacity}]"
    if isinstance(t, REmptySet):
        return "set[empty]"
    return "list[empty]"


class _Checker:
    def __init__(self, spec: Spec) -> None:
        self.spec = spec
        self.errors: list[str] = []
        self.warnings: list[CheckWarning] = []
        self.constants: dict[str, int] = {}
        self.domains: dict[str, tuple[str, ...]] = {}
        self.enum_member_owner: dict[str, str] = {}
        self.var_types: dict[str, RType] = {}
        self.init_values: dict[str, Any] = {}
        self.actions: dict[str, CheckedAction] = {}
        self._global_names: set[str] = set()
        self._inline_enum_seq = 0

    def _err(self, span: Span, msg: str) -> None:
        self.errors.append(f"[check {span}] {msg}")

    def _warn(self, span: Span, msg: str) -> None:
        self.warnings.append(CheckWarning(message=msg, span=span))

    def _claim_global(self, name: str, span: Span, kind: str) -> bool:
        if name in self._global_names:
            self._err(span, f"Duplicate or colliding {kind} name '{name}'")
            return False
        self._global_names.add(name)
        return True

    def run(self) -> CheckedSpec:
        self._collect_constants()
        self._collect_domains()
        self._collect_vars()
        self._check_properties()
        self._check_actions()
        self._check_wf6_liveness()

        if self.errors:
            raise CheckError(self.errors)

        return CheckedSpec(
            spec=self.spec,
            constants=dict(self.constants),
            domains=dict(self.domains),
            enum_member_owner=dict(self.enum_member_owner),
            var_types=dict(self.var_types),
            init_values=dict(self.init_values),
            actions=dict(self.actions),
            warnings=tuple(self.warnings),
        )

    def _resolve_bound(self, b: BoundVal, span: Span) -> Optional[int]:
        if isinstance(b, int):
            return b
        if b not in self.constants:
            self._err(span, f"Bound constant '{b}' is not declared in 'schema.constants'")
            return None
        return self.constants[b]

    def _register_enum(self, name: str, members: tuple[str, ...], span: Span) -> Optional[REnum]:
        seen: set[str] = set()
        for m in members:
            if m in seen:
                self._err(span, f"Duplicate member '{m}' inside enum '{name}'")
                return None
            seen.add(m)
            if not self._claim_global(m, span, f"enum member of '{name}'"):
                return None
            self.enum_member_owner[m] = name
        self.domains[name] = members
        return REnum(name=name, members=members)

    def _resolve_scalar(self, t: TypeAST) -> Optional[RScalar]:
        if isinstance(t, BoolType):
            return RBool()
        if isinstance(t, IntType):
            lo = self._resolve_bound(t.low, t.span)
            hi = self._resolve_bound(t.high, t.span)
            if lo is None or hi is None:
                return None
            if lo > hi:
                self._err(t.span, f"Invalid integer range int[{lo}, {hi}] (low > high)")
                return None
            return RInt(low=lo, high=hi)
        if isinstance(t, EnumType):
            synth = f"_inline_enum_{self._inline_enum_seq}"
            self._inline_enum_seq += 1
            return self._register_enum(synth, t.members, t.span)
        if isinstance(t, DomainRef):
            if t.name not in self.domains:
                self._err(t.span, f"Unknown domain type '{t.name}'")
                return None
            return REnum(name=t.name, members=self.domains[t.name])
        self._err(t.span, "Expected scalar bounded type")
        return None

    def _resolve_type(self, t: TypeAST) -> Optional[RType]:
        if isinstance(t, SetType):
            elem = self._resolve_scalar(t.elem_type)
            cap = self._resolve_bound(t.capacity, t.span)
            if elem is None or cap is None:
                return None
            if cap < 0:
                self._err(t.span, f"Set capacity must be >= 0 (got {cap})")
                return None
            elem_card = _type_cardinality(elem)
            if cap > elem_card:
                self._warn(
                    t.span,
                    f"Set capacity {cap} exceeds element universe size {elem_card}",
                )
            return RSet(elem=elem, capacity=cap)
        if isinstance(t, ListType):
            elem = self._resolve_scalar(t.elem_type)
            cap = self._resolve_bound(t.capacity, t.span)
            if elem is None or cap is None:
                return None
            if cap < 0:
                self._err(t.span, f"List capacity must be >= 0 (got {cap})")
                return None
            return RList(elem=elem, capacity=cap)
        return self._resolve_scalar(t)

    def _collect_constants(self) -> None:
        for c in self.spec.schema.constants:
            if self._claim_global(c.name, c.span, "constant"):
                self.constants[c.name] = c.value

    def _collect_domains(self) -> None:
        for d in self.spec.schema.domains:
            if self._claim_global(d.name, d.span, "domain"):
                self._register_enum(d.name, d.members, d.span)

    def _collect_vars(self) -> None:
        for v in self.spec.schema.vars:
            if not self._claim_global(v.name, v.span, "state variable"):
                continue
            resolved = self._resolve_type(v.type_ann)
            if resolved is None:
                continue
            self.var_types[v.name] = resolved
            init_val, init_type = self._eval_init(v.init)
            if init_type is None:
                continue
            if not _types_compatible(resolved, init_type):
                self._err(
                    v.init.span,
                    f"Initializer for '{v.name}' has type {_fmt_type(init_type)}, expected {_fmt_type(resolved)}",
                )
                continue
            if not self._check_init_bounds(v.name, resolved, init_val, v.init.span):
                continue
            self.init_values[v.name] = init_val

    def _eval_init(self, expr: Expr) -> tuple[Any, Optional[RType]]:
        if isinstance(expr, IntLit):
            return expr.value, RInt(expr.value, expr.value)
        if isinstance(expr, BoolLit):
            return expr.value, RBool()
        if isinstance(expr, Ident):
            if expr.name in self.constants:
                val = self.constants[expr.name]
                return val, RInt(val, val)
            if expr.name in self.enum_member_owner:
                dom = self.enum_member_owner[expr.name]
                return expr.name, REnum(name=dom, members=self.domains[dom])
            self._err(
                expr.span,
                f"Initializer identifier '{expr.name}' must be a declared constant or enum member",
            )
            return None, None
        if isinstance(expr, SetLit):
            if not expr.elements:
                return frozenset(), REmptySet()
            vals: list[Any] = []
            elem_t: Optional[RScalar] = None
            seen: set[Any] = set()
            for el in expr.elements:
                v, vt = self._eval_init(el)
                if vt is None:
                    return None, None
                if not isinstance(vt, (RBool, RInt, REnum)):
                    self._err(el.span, "Set elements must be scalar bounded values")
                    return None, None
                if elem_t is None:
                    elem_t = vt
                elif not _same_scalar_base(elem_t, vt):
                    self._err(el.span, f"Mixed element types in set literal: {_fmt_type(elem_t)} vs {_fmt_type(vt)}")
                    return None, None
                if (type(v), v) in seen:
                    self._err(el.span, f"Duplicate literal element {v!r} in set initializer")
                    return None, None
                seen.add((type(v), v))
                vals.append(v)
            assert elem_t is not None
            return frozenset(vals), RSet(elem=elem_t, capacity=len(vals))
        if isinstance(expr, ListLit):
            if not expr.elements:
                return (), REmptyList()
            vals = []
            elem_t = None
            for el in expr.elements:
                v, vt = self._eval_init(el)
                if vt is None:
                    return None, None
                if not isinstance(vt, (RBool, RInt, REnum)):
                    self._err(el.span, "List elements must be scalar bounded values")
                    return None, None
                if elem_t is None:
                    elem_t = vt
                elif not _same_scalar_base(elem_t, vt):
                    self._err(el.span, f"Mixed element types in list literal: {_fmt_type(elem_t)} vs {_fmt_type(vt)}")
                    return None, None
                vals.append(v)
            assert elem_t is not None
            return tuple(vals), RList(elem=elem_t, capacity=len(vals))
        self._err(expr.span, "Initializer must be a closed constant literal")
        return None, None

    def _check_init_bounds(self, name: str, t: RType, val: Any, span: Span) -> bool:
        if isinstance(t, RInt):
            if isinstance(val, bool) or not (t.low <= val <= t.high):
                self._err(span, f"Initial value {val} for '{name}' is outside int[{t.low}, {t.high}]")
                return False
        elif isinstance(t, RSet):
            if len(val) > t.capacity:
                self._err(span, f"Initial set size {len(val)} for '{name}' exceeds capacity {t.capacity}")
                return False
            if isinstance(t.elem, RInt):
                for el in val:
                    if not (t.elem.low <= el <= t.elem.high):
                        self._err(span, f"Element {el} in '{name}' outside int[{t.elem.low}, {t.elem.high}]")
                        return False
        elif isinstance(t, RList):
            if len(val) > t.capacity:
                self._err(span, f"Initial list length {len(val)} for '{name}' exceeds capacity {t.capacity}")
                return False
            if isinstance(t.elem, RInt):
                for el in val:
                    if not (t.elem.low <= el <= t.elem.high):
                        self._err(span, f"Element {el} in '{name}' outside int[{t.elem.low}, {t.elem.high}]")
                        return False
        return True

    def _check_properties(self) -> None:
        for prop in self.spec.properties:
            pt = self._check_expr(prop.expr, params={}, reads=None)
            if pt is not None and not isinstance(pt, RBool):
                self._err(
                    prop.expr.span,
                    f"Property expression must have type bool (got {_fmt_type(pt)})",
                )

    def _check_actions(self) -> None:
        all_vars = frozenset(self.var_types.keys())
        for act in self.spec.actions:
            if not self._claim_global(act.name, act.span, "action"):
                continue

            if "@fair_weak" in act.decorators and "@fair_strong" in act.decorators:
                self._err(act.span, f"Action '{act.name}' cannot have both @fair_weak and @fair_strong")
            if len(set(act.decorators)) != len(act.decorators):
                self._err(act.span, f"Action '{act.name}' contains duplicate decorators")

            param_types: dict[str, RScalar] = {}
            for p in act.params:
                if p.name in self._global_names or p.name in param_types:
                    self._err(p.span, f"Parameter '{p.name}' shadows an existing name or duplicates another parameter")
                    continue
                resolved = self._resolve_scalar(p.type_ann)
                if resolved is not None:
                    param_types[p.name] = resolved

            reads: set[str] = set()
            for req in act.requires:
                rt = self._check_expr(req.expr, params=param_types, reads=reads)
                if rt is not None and not isinstance(rt, RBool):
                    self._err(
                        req.expr.span,
                        f"require(...) expression must have type bool (got {_fmt_type(rt)})",
                    )

            writes: set[str] = set()
            for assign in act.mutates:
                if assign.target not in self.var_types:
                    self._err(
                        assign.span,
                        f"Assignment target '{assign.target}' is not a declared state variable",
                    )
                    continue
                if assign.target in writes:
                    self._err(
                        assign.span,
                        f"State variable '{assign.target}' is assigned more than once in action '{act.name}'",
                    )
                    continue
                writes.add(assign.target)
                target_t = self.var_types[assign.target]
                rhs_t = self._check_expr(assign.value, params=param_types, reads=reads)
                if rhs_t is None:
                    continue

                if assign.is_any_in:
                    if isinstance(rhs_t, REmptySet):
                        self._err(
                            assign.value.span,
                            "any_in({}) is statically empty and can never produce a successor state",
                        )
                    elif not isinstance(rhs_t, RSet):
                        self._err(
                            assign.value.span,
                            f"any_in(...) requires a set expression (got {_fmt_type(rhs_t)})",
                        )
                    elif not isinstance(target_t, (RBool, RInt, REnum)) or not _same_scalar_base(target_t, rhs_t.elem):
                        self._err(
                            assign.span,
                            f"Cannot assign any_in({_fmt_type(rhs_t)}) to '{assign.target}: {_fmt_type(target_t)}'",
                        )
                else:
                    if not _types_compatible(target_t, rhs_t):
                        self._err(
                            assign.span,
                            f"Cannot assign {_fmt_type(rhs_t)} to '{assign.target}: {_fmt_type(target_t)}'",
                        )

            write_fs = frozenset(writes)
            self.actions[act.name] = CheckedAction(
                decl=act,
                param_types=param_types,
                read_set=frozenset(reads),
                write_set=write_fs,
                frame_vars=all_vars - write_fs,
            )

    def _check_wf6_liveness(self) -> None:
        has_liveness = any(p.temporal in LIVENESS_OPS for p in self.spec.properties)
        has_fairness = any(
            ("@fair_weak" in a.decl.decorators or "@fair_strong" in a.decl.decorators)
            for a in self.actions.values()
        )
        if has_liveness and not has_fairness:
            first_live = next(p for p in self.spec.properties if p.temporal in LIVENESS_OPS)
            self._warn(
                first_live.span,
                "WF-6: liveness property declared with no @fair_weak/@fair_strong actions",
            )

    def _check_expr(
        self,
        expr: Expr,
        params: dict[str, RScalar],
        reads: Optional[set[str]],
    ) -> Optional[RType]:
        if isinstance(expr, IntLit):
            return RInt(expr.value, expr.value)
        if isinstance(expr, BoolLit):
            return RBool()
        if isinstance(expr, Ident):
            if expr.name in params:
                return params[expr.name]
            if expr.name in self.var_types:
                if reads is not None:
                    reads.add(expr.name)
                return self.var_types[expr.name]
            if expr.name in self.constants:
                val = self.constants[expr.name]
                return RInt(val, val)
            if expr.name in self.enum_member_owner:
                dom = self.enum_member_owner[expr.name]
                return REnum(name=dom, members=self.domains[dom])
            self._err(expr.span, f"Undeclared identifier '{expr.name}'")
            return None

        if isinstance(expr, SetLit):
            if not expr.elements:
                return REmptySet()
            elem_t: Optional[RScalar] = None
            for el in expr.elements:
                et = self._check_expr(el, params, reads)
                if et is None:
                    return None
                if not isinstance(et, (RBool, RInt, REnum)):
                    self._err(el.span, f"Set element must be scalar (got {_fmt_type(et)})")
                    return None
                if elem_t is None:
                    elem_t = et
                elif not _same_scalar_base(elem_t, et):
                    self._err(el.span, f"Inconsistent set element types: {_fmt_type(elem_t)} vs {_fmt_type(et)}")
                    return None
            assert elem_t is not None
            return RSet(elem=elem_t, capacity=len(expr.elements))

        if isinstance(expr, ListLit):
            if not expr.elements:
                return REmptyList()
            elem_t = None
            for el in expr.elements:
                et = self._check_expr(el, params, reads)
                if et is None:
                    return None
                if not isinstance(et, (RBool, RInt, REnum)):
                    self._err(el.span, f"List element must be scalar (got {_fmt_type(et)})")
                    return None
                if elem_t is None:
                    elem_t = et
                elif not _same_scalar_base(elem_t, et):
                    self._err(el.span, f"Inconsistent list element types: {_fmt_type(elem_t)} vs {_fmt_type(et)}")
                    return None
            assert elem_t is not None
            return RList(elem=elem_t, capacity=len(expr.elements))

        if isinstance(expr, UnaryOp):
            ot = self._check_expr(expr.operand, params, reads)
            if ot is None:
                return None
            if expr.op == "not":
                if not isinstance(ot, RBool):
                    self._err(expr.span, f"'not' requires bool (got {_fmt_type(ot)})")
                    return None
                return RBool()
            if not isinstance(ot, RInt):
                self._err(expr.span, f"Unary '-' requires int (got {_fmt_type(ot)})")
                return None
            return RInt(-ot.high, -ot.low)

        if isinstance(expr, SizeCall):
            at = self._check_expr(expr.arg, params, reads)
            if at is None:
                return None
            if isinstance(at, (REmptySet, REmptyList)):
                return RInt(0, 0)
            if isinstance(at, (RSet, RList)):
                return RInt(0, at.capacity)
            self._err(expr.span, f"size(...) requires a set or list (got {_fmt_type(at)})")
            return None

        if isinstance(expr, BinaryOp):
            lt = self._check_expr(expr.left, params, reads)
            rt = self._check_expr(expr.right, params, reads)
            if lt is None or rt is None:
                return None
            op = expr.op

            if op in ("and", "or", "=>"):
                if not (isinstance(lt, RBool) and isinstance(rt, RBool)):
                    self._err(expr.span, f"Operator '{op}' requires (bool, bool), got ({_fmt_type(lt)}, {_fmt_type(rt)})")
                    return None
                return RBool()

            if op in ("+", "*", "/", "%"):
                if not (isinstance(lt, RInt) and isinstance(rt, RInt)):
                    self._err(expr.span, f"Operator '{op}' requires (int, int), got ({_fmt_type(lt)}, {_fmt_type(rt)})")
                    return None
                if op in ("/", "%") and rt.low == 0 and rt.high == 0:
                    self._err(expr.right.span, "Division/modulo by constant zero")
                    return None
                if op == "+":
                    return RInt(lt.low + rt.low, lt.high + rt.high)
                if op == "*":
                    prods = [lt.low * rt.low, lt.low * rt.high, lt.high * rt.low, lt.high * rt.high]
                    return RInt(min(prods), max(prods))
                return RInt(min(lt.low, -lt.high), max(abs(lt.low), abs(lt.high)))

            if op == "-":
                if isinstance(lt, RInt) and isinstance(rt, RInt):
                    return RInt(lt.low - rt.high, lt.high - rt.low)
                if isinstance(lt, (RSet, REmptySet)) and isinstance(rt, (RSet, REmptySet)):
                    return self._unify_set_op(op, lt, rt, expr.span)
                self._err(expr.span, f"Operator '-' requires two ints or two sets, got ({_fmt_type(lt)}, {_fmt_type(rt)})")
                return None

            if op in ("union", "intersect"):
                return self._unify_set_op(op, lt, rt, expr.span)

            if op in ("<", "<=", ">", ">="):
                if not (isinstance(lt, RInt) and isinstance(rt, RInt)):
                    self._err(expr.span, f"Operator '{op}' requires (int, int), got ({_fmt_type(lt)}, {_fmt_type(rt)})")
                    return None
                return RBool()

            if op in ("==", "!="):
                if isinstance(lt, (REmptySet, REmptyList)) and type(lt) is type(rt):
                    self._err(expr.span, f"Ambiguous '{op}' comparison between two untyped empty collections")
                    return None
                if not _types_compatible(lt, rt):
                    self._err(expr.span, f"Incompatible types for '{op}': {_fmt_type(lt)} vs {_fmt_type(rt)}")
                    return None
                return RBool()

            if op in ("in", "not_in"):
                if isinstance(rt, (REmptySet, REmptyList)):
                    if not isinstance(lt, (RBool, RInt, REnum)):
                        self._err(expr.left.span, f"Membership LHS must be scalar (got {_fmt_type(lt)})")
                        return None
                    return RBool()
                if isinstance(rt, (RSet, RList)) and isinstance(lt, (RBool, RInt, REnum)):
                    if not _same_scalar_base(lt, rt.elem):
                        self._err(expr.span, f"Type mismatch in '{op}': {_fmt_type(lt)} vs {_fmt_type(rt)}")
                        return None
                    return RBool()
                self._err(expr.span, f"Operator '{op}' requires (scalar, set|list), got ({_fmt_type(lt)}, {_fmt_type(rt)})")
                return None

            if op == "subseteq":
                if isinstance(lt, REmptySet) and isinstance(rt, REmptySet):
                    self._err(expr.span, "Ambiguous 'subseteq' between two untyped empty sets")
                    return None
                if not (isinstance(lt, (RSet, REmptySet)) and isinstance(rt, (RSet, REmptySet))):
                    self._err(expr.span, f"Operator 'subseteq' requires two sets, got ({_fmt_type(lt)}, {_fmt_type(rt)})")
                    return None
                if not _types_compatible(lt, rt):
                    self._err(expr.span, f"Incompatible set element types in 'subseteq': {_fmt_type(lt)} vs {_fmt_type(rt)}")
                    return None
                return RBool()

            self._err(expr.span, f"Unknown binary operator '{op}'")
            return None

        self._err(expr.span, f"Unsupported expression node {type(expr).__name__}")
        return None

    def _unify_set_op(self, op: str, lt: RType, rt: RType, span: Span) -> Optional[RType]:
        if isinstance(lt, REmptySet) and isinstance(rt, REmptySet):
            return REmptySet()
        if isinstance(lt, REmptySet) and isinstance(rt, RSet):
            return REmptySet() if op in ("intersect", "-") else rt
        if isinstance(rt, REmptySet) and isinstance(lt, RSet):
            return REmptySet() if op == "intersect" else lt
        if isinstance(lt, RSet) and isinstance(rt, RSet):
            if not _same_scalar_base(lt.elem, rt.elem):
                self._err(span, f"Set operator '{op}' requires matching element types, got {_fmt_type(lt)} and {_fmt_type(rt)}")
                return None
            u = _type_cardinality(lt.elem)
            if op == "union":
                return RSet(elem=lt.elem, capacity=min(u, lt.capacity + rt.capacity))
            if op == "intersect":
                return RSet(elem=lt.elem, capacity=min(lt.capacity, rt.capacity))
            return RSet(elem=lt.elem, capacity=lt.capacity)
        self._err(span, f"Set operator '{op}' requires two sets, got ({_fmt_type(lt)}, {_fmt_type(rt)})")
        return None


def check(spec: Spec) -> CheckedSpec:
    """Type-check a parsed TLA-J Spec and return a CheckedSpec with frame/lock metadata."""
    return _Checker(spec).run()
