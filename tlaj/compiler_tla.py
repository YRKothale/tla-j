"""Trusted TLA+ kernel emitter (`[[S]]`: CheckedSpec -> TLA+ module + TLC .cfg).

Implements the small, syntax-directed, structure-preserving translation kernel
from Technical Report A §6 and Vericoding over Vibecoding §5.1, enabling
differential testing against TLC and Apalache.
"""

from __future__ import annotations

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


def _apalache_type(t: RType) -> str:
    if isinstance(t, RBool):
        return "Bool"
    if isinstance(t, RInt):
        return "Int"
    if isinstance(t, REnum):
        return "Str"
    if isinstance(t, RSet):
        return f"Set({_apalache_type(t.elem)})"
    if isinstance(t, RList):
        return f"Seq({_apalache_type(t.elem)})"
    raise TypeError(f"Unsupported type for Apalache annotation: {t}")


def _tla_scalar_domain(t: RScalar) -> str:
    if isinstance(t, RBool):
        return "BOOLEAN"
    if isinstance(t, RInt):
        return f"({t.low}..{t.high})"
    if isinstance(t, REnum):
        if t.name.startswith("_inline_enum_"):
            return "{" + ", ".join(f'"{m}"' for m in t.members) + "}"
        return t.name
    raise TypeError(f"Unsupported scalar domain: {t}")


def _tla_typeok_clause(name: str, t: RType) -> list[str]:
    if isinstance(t, (RBool, RInt, REnum)):
        return [rf"{name} \in {_tla_scalar_domain(t)}"]
    if isinstance(t, RSet):
        return [
            rf"{name} \subseteq {_tla_scalar_domain(t.elem)}",
            f"Cardinality({name}) <= {t.capacity}",
        ]
    if isinstance(t, RList):
        return [
            rf"{name} \in Seq({_tla_scalar_domain(t.elem)})",
            f"Len({name}) <= {t.capacity}",
        ]
    raise TypeError(f"Unsupported variable type: {t}")


def _tla_init_val(val: object, t: RType) -> str:
    if isinstance(t, RBool):
        return "TRUE" if val else "FALSE"
    if isinstance(t, RInt):
        return str(val)
    if isinstance(t, REnum):
        return f'"{val}"'
    if isinstance(t, RSet):
        assert isinstance(val, frozenset)
        if not val:
            return "{}"
        items = sorted(_tla_init_val(el, t.elem) for el in val)
        return "{" + ", ".join(items) + "}"
    if isinstance(t, RList):
        assert isinstance(val, tuple)
        if not val:
            return "<<>>"
        return "<<" + ", ".join(_tla_init_val(el, t.elem) for el in val) + ">>"
    raise TypeError(f"Unsupported init value type: {t}")


class _TLAExprEmitter:
    def __init__(self, checked: CheckedSpec, param_types: dict[str, RScalar] | None = None) -> None:
        self.checked = checked
        self.param_types = param_types or {}

    def _is_set_expr(self, expr: Expr) -> bool:
        if isinstance(expr, SetLit):
            return True
        if isinstance(expr, Ident):
            t = self.checked.var_types.get(expr.name)
            return isinstance(t, RSet)
        if isinstance(expr, BinaryOp):
            if expr.op in ("union", "intersect"):
                return True
            if expr.op == "-":
                return self._is_set_expr(expr.left)
        return False

    def _is_list_expr(self, expr: Expr) -> bool:
        if isinstance(expr, ListLit):
            return True
        if isinstance(expr, Ident):
            t = self.checked.var_types.get(expr.name)
            return isinstance(t, RList)
        return False

    def emit(self, expr: Expr) -> str:
        if isinstance(expr, IntLit):
            return str(expr.value)
        if isinstance(expr, BoolLit):
            return "TRUE" if expr.value else "FALSE"
        if isinstance(expr, Ident):
            if expr.name in self.checked.enum_member_owner and expr.name not in self.param_types:
                return f'"{expr.name}"'
            return expr.name
        if isinstance(expr, SetLit):
            if not expr.elements:
                return "{}"
            return "{" + ", ".join(self.emit(e) for e in expr.elements) + "}"
        if isinstance(expr, ListLit):
            if not expr.elements:
                return "<<>>"
            return "<<" + ", ".join(self.emit(e) for e in expr.elements) + ">>"
        if isinstance(expr, UnaryOp):
            if expr.op == "not":
                return f"(~({self.emit(expr.operand)}))"
            return f"(-({self.emit(expr.operand)}))"
        if isinstance(expr, SizeCall):
            if self._is_list_expr(expr.arg):
                return f"Len({self.emit(expr.arg)})"
            return f"Cardinality({self.emit(expr.arg)})"
        if isinstance(expr, BinaryOp):
            l = self.emit(expr.left)
            r = self.emit(expr.right)
            op = expr.op
            if op == "and":
                return rf"({l} /\ {r})"
            if op == "or":
                return rf"({l} \/ {r})"
            if op == "=>":
                return f"({l} => {r})"
            if op == "==":
                return f"({l} = {r})"
            if op == "!=":
                return f"({l} # {r})"
            if op in ("<", "<=", ">", ">=", "+", "*"):
                return f"({l} {op} {r})"
            if op == "-":
                if self._is_set_expr(expr.left):
                    return rf"({l} \ {r})"
                return f"({l} - {r})"
            if op == "/":
                return rf"({l} \div {r})"
            if op == "%":
                return f"({l} % {r})"
            if op == "union":
                return rf"({l} \cup {r})"
            if op == "intersect":
                return rf"({l} \cap {r})"
            if op == "subseteq":
                return rf"({l} \subseteq {r})"
            if op == "in":
                if self._is_list_expr(expr.right):
                    return rf"(\E _idx \in 1..Len({r}) : {r}[_idx] = {l})"
                return rf"({l} \in {r})"
            if op == "not_in":
                if self._is_list_expr(expr.right):
                    return rf"(~(\E _idx \in 1..Len({r}) : {r}[_idx] = {l}))"
                return rf"({l} \notin {r})"
        raise TypeError(f"Cannot emit TLA+ for {type(expr).__name__}")


def _action_existential(act: CheckedAction) -> str:
    name = act.decl.name
    if not act.decl.params:
        return name
    binders = ", ".join(
        rf"{p.name} \in {_tla_scalar_domain(act.param_types[p.name])}"
        for p in act.decl.params
    )
    args = ", ".join(p.name for p in act.decl.params)
    return rf"(\E {binders} : {name}({args}))"


def compile_to_tlaplus(checked: CheckedSpec, module_name: str = "TLAJSpec") -> str:
    """Emit a complete, Apalache-annotated TLA+ module from a CheckedSpec."""
    lines: list[str] = []
    lines.append(f"---- MODULE {module_name} ----")
    lines.append("EXTENDS Integers, FiniteSets, Sequences")
    lines.append("")

    if checked.constants:
        lines.append(r"\* Schema constants")
        for cname, cval in checked.constants.items():
            lines.append(f"{cname} == {cval}")
        lines.append("")

    named_domains = {k: v for k, v in checked.domains.items() if not k.startswith("_inline_enum_")}
    if named_domains:
        lines.append(r"\* Finite domains")
        for dname, members in named_domains.items():
            elems = ", ".join(f'"{m}"' for m in members)
            lines.append(f"{dname} == {{{elems}}}")
        lines.append("")

    var_names = list(checked.var_types.keys())
    lines.append("VARIABLES")
    for idx, vname in enumerate(var_names):
        sep = "," if idx < len(var_names) - 1 else ""
        ap_t = _apalache_type(checked.var_types[vname])
        lines.append(rf"  \* @type: {ap_t};")
        lines.append(f"  {vname}{sep}")
    lines.append("")
    lines.append(f"vars == <<{', '.join(var_names)}>>")
    lines.append("")

    lines.append("TypeOK ==")
    for vname, vt in checked.var_types.items():
        for clause in _tla_typeok_clause(vname, vt):
            lines.append(rf"  /\ {clause}")
    lines.append("")

    lines.append("Init ==")
    for vname, vt in checked.var_types.items():
        val = checked.init_values[vname]
        lines.append(rf"  /\ {vname} = {_tla_init_val(val, vt)}")
    lines.append("")

    for act_name, act in checked.actions.items():
        emitter = _TLAExprEmitter(checked, act.param_types)
        params_sig = "(" + ", ".join(p.name for p in act.decl.params) + ")" if act.decl.params else ""
        if act.decl.decorators:
            lines.append(rf"\* Decorators: {' '.join(act.decl.decorators)}")
        lines.append(f"{act_name}{params_sig} ==")
        for req in act.decl.requires:
            lines.append(rf"  /\ {emitter.emit(req.expr)}")
        for assign in act.decl.mutates:
            rhs = emitter.emit(assign.value)
            if assign.is_any_in:
                lines.append(rf"  /\ {assign.target}' \in {rhs}")
            else:
                lines.append(rf"  /\ {assign.target}' = {rhs}")
        if act.frame_vars:
            frame_list = ", ".join(sorted(act.frame_vars))
            lines.append(rf"  /\ UNCHANGED <<{frame_list}>>  \* compiler-injected frame")
        lines.append("")

    lines.append("Next ==")
    for act in checked.actions.values():
        lines.append(rf"  \/ {_action_existential(act)}")
    lines.append(r"  \/ UNCHANGED vars  \* implicit stuttering")
    lines.append("")

    fairness_terms: list[str] = []
    for act in checked.actions.values():
        closed = _action_existential(act)
        if "@fair_weak" in act.decl.decorators:
            fairness_terms.append(f"WF_vars({closed})")
        elif "@fair_strong" in act.decl.decorators:
            fairness_terms.append(f"SF_vars({closed})")
    lines.append("Spec ==")
    lines.append(r"  /\ Init")
    lines.append(r"  /\ [][Next]_vars")
    for ft in fairness_terms:
        lines.append(rf"  /\ {ft}")
    lines.append("")

    prop_emitter = _TLAExprEmitter(checked)
    safety_idx = 0
    live_idx = 0
    for prop in checked.spec.properties:
        e = prop_emitter.emit(prop.expr)
        if prop.temporal == "always":
            lines.append(f"Inv_{safety_idx} == {e}")
            safety_idx += 1
        elif prop.temporal == "never":
            lines.append(f"Inv_{safety_idx} == ~({e})")
            safety_idx += 1
        elif prop.temporal == "eventually":
            lines.append(f"Live_{live_idx} == <>({e})")
            live_idx += 1
        elif prop.temporal == "eventually always":
            lines.append(f"Live_{live_idx} == <>[]({e})")
            live_idx += 1
        elif prop.temporal == "always eventually":
            lines.append(f"Live_{live_idx} == []<>({e})")
            live_idx += 1

    lines.append("")
    lines.append("====")
    return "\n".join(lines) + "\n"


def compile_to_tlc_cfg(checked: CheckedSpec) -> str:
    """Emit a matching TLC .cfg file for differential checking."""
    lines = ["SPECIFICATION Spec", "INVARIANT TypeOK"]
    safety_idx = 0
    live_idx = 0
    for prop in checked.spec.properties:
        if prop.temporal in ("always", "never"):
            lines.append(f"INVARIANT Inv_{safety_idx}")
            safety_idx += 1
        else:
            lines.append(f"PROPERTY Live_{live_idx}")
            live_idx += 1
    return "\n".join(lines) + "\n"
