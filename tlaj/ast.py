"""Abstract Syntax Tree definitions for TLA-J v1.0."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Literal, Union

TemporalOp = Literal[
    "always",
    "never",
    "eventually",
    "eventually always",
    "always eventually",
]
Decorator = Literal["@atomic", "@fair_weak", "@fair_strong", "@ask_first"]
BoundVal = Union[int, str]


@dataclass(frozen=True)
class Span:
    line: int
    col: int

    def __str__(self) -> str:
        return f"{self.line}:{self.col}"


@dataclass(frozen=True)
class BoolType:
    span: Span


@dataclass(frozen=True)
class IntType:
    low: BoundVal
    high: BoundVal
    span: Span


@dataclass(frozen=True)
class EnumType:
    members: tuple[str, ...]
    span: Span


@dataclass(frozen=True)
class DomainRef:
    name: str
    span: Span


@dataclass(frozen=True)
class SetType:
    elem_type: ScalarTypeAST
    capacity: BoundVal
    span: Span


@dataclass(frozen=True)
class ListType:
    elem_type: ScalarTypeAST
    capacity: BoundVal
    span: Span


ScalarTypeAST = Union[BoolType, IntType, EnumType, DomainRef]
TypeAST = Union[ScalarTypeAST, SetType, ListType]


@dataclass(frozen=True)
class IntLit:
    value: int
    span: Span


@dataclass(frozen=True)
class BoolLit:
    value: bool
    span: Span


@dataclass(frozen=True)
class Ident:
    name: str
    span: Span


@dataclass(frozen=True)
class SetLit:
    elements: tuple[Expr, ...]
    span: Span


@dataclass(frozen=True)
class ListLit:
    elements: tuple[Expr, ...]
    span: Span


@dataclass(frozen=True)
class UnaryOp:
    op: Literal["-", "not"]
    operand: Expr
    span: Span


@dataclass(frozen=True)
class BinaryOp:
    op: str
    left: Expr
    right: Expr
    span: Span


@dataclass(frozen=True)
class SizeCall:
    arg: Expr
    span: Span


Expr = Union[IntLit, BoolLit, Ident, SetLit, ListLit, UnaryOp, BinaryOp, SizeCall]


@dataclass(frozen=True)
class ConstDecl:
    name: str
    value: int
    span: Span


@dataclass(frozen=True)
class DomainDecl:
    name: str
    members: tuple[str, ...]
    span: Span


@dataclass(frozen=True)
class VarDecl:
    name: str
    type_ann: TypeAST
    init: Expr
    span: Span


@dataclass(frozen=True)
class SchemaBlock:
    constants: tuple[ConstDecl, ...]
    domains: tuple[DomainDecl, ...]
    vars: tuple[VarDecl, ...]
    span: Span


@dataclass(frozen=True)
class PropertyDecl:
    temporal: TemporalOp
    expr: Expr
    span: Span


@dataclass(frozen=True)
class ParamDecl:
    name: str
    type_ann: ScalarTypeAST
    span: Span


@dataclass(frozen=True)
class RequireClause:
    expr: Expr
    span: Span


@dataclass(frozen=True)
class Assignment:
    target: str
    value: Expr
    is_any_in: bool
    span: Span


@dataclass(frozen=True)
class ActionDecl:
    name: str
    decorators: tuple[Decorator, ...]
    params: tuple[ParamDecl, ...]
    requires: tuple[RequireClause, ...]
    mutates: tuple[Assignment, ...]
    span: Span


@dataclass(frozen=True)
class Spec:
    schema: SchemaBlock
    properties: tuple[PropertyDecl, ...]
    actions: tuple[ActionDecl, ...]
    span: Span


def pretty_expr(expr: Expr) -> str:
    """Render an expression in canonical TLA-J v1.0 syntax (for ITF/MCS diagnostics)."""
    if isinstance(expr, IntLit):
        return str(expr.value)
    if isinstance(expr, BoolLit):
        return "true" if expr.value else "false"
    if isinstance(expr, Ident):
        return expr.name
    if isinstance(expr, SetLit):
        if not expr.elements:
            return "{}"
        return "{" + ", ".join(pretty_expr(e) for e in expr.elements) + "}"
    if isinstance(expr, ListLit):
        if not expr.elements:
            return "[]"
        return "[" + ", ".join(pretty_expr(e) for e in expr.elements) + "]"
    if isinstance(expr, UnaryOp):
        if expr.op == "not":
            return f"not {pretty_expr(expr.operand)}"
        return f"-{pretty_expr(expr.operand)}"
    if isinstance(expr, SizeCall):
        return f"size({pretty_expr(expr.arg)})"
    if isinstance(expr, BinaryOp):
        return f"({pretty_expr(expr.left)} {expr.op} {pretty_expr(expr.right)})"
    raise TypeError(f"Unknown AST expression node: {type(expr).__name__}")
