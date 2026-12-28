"""Strict indentation-aware lexer and recursive-descent parser for TLA-J v1.0."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Optional

from .ast import (
    ActionDecl,
    Assignment,
    BinaryOp,
    BoolLit,
    BoolType,
    BoundVal,
    ConstDecl,
    Decorator,
    DomainDecl,
    DomainRef,
    EnumType,
    Expr,
    Ident,
    IntLit,
    IntType,
    ListLit,
    ListType,
    ParamDecl,
    PropertyDecl,
    RequireClause,
    ScalarTypeAST,
    SchemaBlock,
    SetLit,
    SetType,
    SizeCall,
    Span,
    Spec,
    TemporalOp,
    TypeAST,
    UnaryOp,
    VarDecl,
)

KEYWORDS: dict[str, str] = {
    "schema": "SCHEMA",
    "constants": "CONSTANTS",
    "domains": "DOMAINS",
    "vars": "VARS",
    "properties": "PROPERTIES",
    "action": "ACTION",
    "require": "REQUIRE",
    "mutates": "MUTATES",
    "bool": "BOOL_KW",
    "int": "INT_KW",
    "enum": "ENUM_KW",
    "set": "SET_KW",
    "list": "LIST_KW",
    "true": "TRUE",
    "false": "FALSE",
    "and": "AND",
    "or": "OR",
    "not": "NOT",
    "in": "IN",
    "not_in": "NOT_IN",
    "subseteq": "SUBSETEQ",
    "union": "UNION",
    "intersect": "INTERSECT",
    "size": "SIZE",
    "any_in": "ANY_IN",
    "always": "ALWAYS",
    "never": "NEVER",
    "eventually": "EVENTUALLY",
}

VALID_DECORATORS: frozenset[str] = frozenset(
    {"@atomic", "@fair_weak", "@fair_strong", "@ask_first"}
)

TWO_CHAR_OPS: dict[str, str] = {
    "==": "EQEQ",
    "!=": "NEQ",
    "<=": "LTE",
    ">=": "GTE",
    "=>": "IMPLIES",
}

ONE_CHAR_OPS: dict[str, str] = {
    "=": "EQ",
    "<": "LT",
    ">": "GT",
    "+": "PLUS",
    "-": "MINUS",
    "*": "STAR",
    "/": "SLASH",
    "%": "PERCENT",
    ":": "COLON",
    ",": "COMMA",
    "(": "LPAREN",
    ")": "RPAREN",
    "{": "LBRACE",
    "}": "RBRACE",
    "[": "LBRACKET",
    "]": "RBRACKET",
}

REL_OP_KINDS: frozenset[str] = frozenset(
    {"EQEQ", "NEQ", "LT", "LTE", "GT", "GTE", "IN", "NOT_IN", "SUBSETEQ"}
)


class ParseError(Exception):
    def __init__(self, message: str, span: Span) -> None:
        super().__init__(f"[parse {span}] {message}")
        self.message = message
        self.span = span


@dataclass(frozen=True)
class Token:
    kind: str
    value: str
    span: Span


def _is_ident_start(ch: str) -> bool:
    return ("a" <= ch <= "z") or ("A" <= ch <= "Z")


def _is_ident_cont(ch: str) -> bool:
    return _is_ident_start(ch) or ("0" <= ch <= "9") or ch == "_"


def tokenize(source: str) -> list[Token]:
    """Tokenize TLA-J source enforcing canonical 2-space indentation."""
    tokens: list[Token] = []
    indent_stack: list[int] = [0]
    lines = source.replace("\r\n", "\n").replace("\r", "\n").split("\n")

    for line_no, raw_line in enumerate(lines, start=1):
        code = raw_line.split("#", 1)[0].rstrip(" ")
        if "\t" in code:
            tab_col = code.index("\t") + 1
            raise ParseError("Tabs are forbidden; use 2-space indentation", Span(line_no, tab_col))
        if not code:
            continue

        spaces = len(code) - len(code.lstrip(" "))
        if spaces % 2 != 0:
            raise ParseError(
                f"Indentation must be a multiple of 2 spaces (got {spaces})",
                Span(line_no, 1),
            )

        current = indent_stack[-1]
        if spaces > current:
            if spaces - current != 2:
                raise ParseError(
                    f"Indentation jump must be exactly 2 spaces ({current} -> {spaces})",
                    Span(line_no, 1),
                )
            indent_stack.append(spaces)
            tokens.append(Token("INDENT", "", Span(line_no, 1)))
        elif spaces < current:
            while indent_stack and spaces < indent_stack[-1]:
                indent_stack.pop()
                tokens.append(Token("DEDENT", "", Span(line_no, 1)))
            if not indent_stack or indent_stack[-1] != spaces:
                raise ParseError(
                    f"Inconsistent dedent to column {spaces + 1}",
                    Span(line_no, 1),
                )

        i = spaces
        n = len(code)
        while i < n:
            ch = code[i]
            col = i + 1
            if ch == " ":
                i += 1
                continue

            if ch == "@":
                j = i + 1
                while j < n and _is_ident_cont(code[j]):
                    j += 1
                dec = code[i:j]
                if dec not in VALID_DECORATORS:
                    raise ParseError(f"Unknown decorator '{dec}'", Span(line_no, col))
                tokens.append(Token("DECORATOR", dec, Span(line_no, col)))
                i = j
                continue

            if i + 1 < n and code[i : i + 2] in TWO_CHAR_OPS:
                op = code[i : i + 2]
                tokens.append(Token(TWO_CHAR_OPS[op], op, Span(line_no, col)))
                i += 2
                continue

            if ch in ONE_CHAR_OPS:
                tokens.append(Token(ONE_CHAR_OPS[ch], ch, Span(line_no, col)))
                i += 1
                continue

            if "0" <= ch <= "9":
                j = i + 1
                while j < n and "0" <= code[j] <= "9":
                    j += 1
                num = code[i:j]
                if len(num) > 1 and num[0] == "0":
                    raise ParseError(
                        f"Leading zeros forbidden in integer literal '{num}'",
                        Span(line_no, col),
                    )
                if j < n and _is_ident_start(code[j]):
                    raise ParseError(
                        f"Invalid identifier starting with digit near '{code[i : j + 1]}'",
                        Span(line_no, col),
                    )
                tokens.append(Token("INT", num, Span(line_no, col)))
                i = j
                continue

            if _is_ident_start(ch):
                j = i + 1
                while j < n and _is_ident_cont(code[j]):
                    j += 1
                word = code[i:j]
                kind = KEYWORDS.get(word, "IDENT")
                tokens.append(Token(kind, word, Span(line_no, col)))
                i = j
                continue

            raise ParseError(f"Unexpected character {ch!r}", Span(line_no, col))

        tokens.append(Token("NEWLINE", "\n", Span(line_no, n + 1)))

    eof_span = Span(len(lines) + 1, 1)
    while len(indent_stack) > 1:
        indent_stack.pop()
        tokens.append(Token("DEDENT", "", eof_span))
    tokens.append(Token("EOF", "", eof_span))
    return tokens


class Parser:
    def __init__(self, tokens: list[Token]) -> None:
        self._tokens = tokens
        self._pos = 0

    def _peek(self, offset: int = 0) -> Token:
        idx = self._pos + offset
        if idx >= len(self._tokens):
            return self._tokens[-1]
        return self._tokens[idx]

    def _check(self, kind: str) -> bool:
        return self._peek().kind == kind

    def _advance(self) -> Token:
        tok = self._tokens[self._pos]
        self._pos += 1
        return tok

    def _match(self, kind: str) -> Optional[Token]:
        if self._check(kind):
            return self._advance()
        return None

    def _expect(self, kind: str, desc: Optional[str] = None) -> Token:
        tok = self._peek()
        if tok.kind != kind:
            expected = desc or kind
            got = f"{tok.kind}({tok.value!r})" if tok.value else tok.kind
            raise ParseError(f"Expected {expected}, got {got}", tok.span)
        return self._advance()

    def parse_spec(self) -> Spec:
        start = self._peek().span
        schema = self._parse_schema()
        properties = self._parse_properties()
        actions = self._parse_actions()
        self._expect("EOF", "end of specification")
        return Spec(schema=schema, properties=properties, actions=actions, span=start)

    def _parse_schema(self) -> SchemaBlock:
        tok = self._expect("SCHEMA", "'schema'")
        self._expect("COLON", "':'")
        self._expect("NEWLINE", "newline")
        self._expect("INDENT", "2-space indent under 'schema:'")

        constants: tuple[ConstDecl, ...] = ()
        domains: tuple[DomainDecl, ...] = ()

        if self._check("CONSTANTS"):
            constants = self._parse_constants()
        if self._check("DOMAINS"):
            domains = self._parse_domains()
        vars_decls = self._parse_vars()

        self._expect("DEDENT", "dedent after 'schema:' block")
        return SchemaBlock(constants=constants, domains=domains, vars=vars_decls, span=tok.span)

    def _parse_constants(self) -> tuple[ConstDecl, ...]:
        self._expect("CONSTANTS", "'constants'")
        self._expect("COLON", "':'")
        self._expect("NEWLINE", "newline")
        self._expect("INDENT", "4-space indent under 'constants:'")

        decls: list[ConstDecl] = []
        while not self._check("DEDENT"):
            name_tok = self._expect("IDENT", "constant identifier")
            self._expect("COLON", "':'")
            self._expect("INT_KW", "'int'")
            self._expect("EQ", "'='")
            val = self._parse_signed_int()
            self._expect("NEWLINE", "newline")
            decls.append(ConstDecl(name=name_tok.value, value=val, span=name_tok.span))
        if not decls:
            raise ParseError("'constants:' block cannot be empty", self._peek().span)
        self._expect("DEDENT", "dedent after 'constants:' block")
        return tuple(decls)

    def _parse_domains(self) -> tuple[DomainDecl, ...]:
        self._expect("DOMAINS", "'domains'")
        self._expect("COLON", "':'")
        self._expect("NEWLINE", "newline")
        self._expect("INDENT", "4-space indent under 'domains:'")

        decls: list[DomainDecl] = []
        while not self._check("DEDENT"):
            name_tok = self._expect("IDENT", "domain identifier")
            self._expect("COLON", "':'")
            enum_t = self._parse_enum_type()
            self._expect("NEWLINE", "newline")
            decls.append(DomainDecl(name=name_tok.value, members=enum_t.members, span=name_tok.span))
        if not decls:
            raise ParseError("'domains:' block cannot be empty", self._peek().span)
        self._expect("DEDENT", "dedent after 'domains:' block")
        return tuple(decls)

    def _parse_vars(self) -> tuple[VarDecl, ...]:
        self._expect("VARS", "'vars'")
        self._expect("COLON", "':'")
        self._expect("NEWLINE", "newline")
        self._expect("INDENT", "4-space indent under 'vars:'")

        decls: list[VarDecl] = []
        while not self._check("DEDENT"):
            name_tok = self._expect("IDENT", "variable identifier")
            self._expect("COLON", "':'")
            type_ann = self._parse_bounded_type()
            self._expect("EQ", "'='")
            init_expr = self._parse_init_expr()
            self._expect("NEWLINE", "newline")
            decls.append(VarDecl(name=name_tok.value, type_ann=type_ann, init=init_expr, span=name_tok.span))
        if not decls:
            raise ParseError("'vars:' block requires at least one state variable", self._peek().span)
        self._expect("DEDENT", "dedent after 'vars:' block")
        return tuple(decls)

    def _parse_bounded_type(self) -> TypeAST:
        tok = self._peek()
        if tok.kind == "SET_KW":
            self._advance()
            self._expect("LBRACKET", "'['")
            elem = self._parse_scalar_type()
            self._expect("COMMA", "','")
            cap = self._parse_bound_val()
            self._expect("RBRACKET", "']'")
            return SetType(elem_type=elem, capacity=cap, span=tok.span)
        if tok.kind == "LIST_KW":
            self._advance()
            self._expect("LBRACKET", "'['")
            elem = self._parse_scalar_type()
            self._expect("COMMA", "','")
            cap = self._parse_bound_val()
            self._expect("RBRACKET", "']'")
            return ListType(elem_type=elem, capacity=cap, span=tok.span)
        return self._parse_scalar_type()

    def _parse_scalar_type(self) -> ScalarTypeAST:
        tok = self._peek()
        if tok.kind == "BOOL_KW":
            self._advance()
            return BoolType(span=tok.span)
        if tok.kind == "INT_KW":
            self._advance()
            self._expect("LBRACKET", "'[' (unbounded 'int' is forbidden)")
            low = self._parse_bound_val()
            self._expect("COMMA", "','")
            high = self._parse_bound_val()
            self._expect("RBRACKET", "']'")
            return IntType(low=low, high=high, span=tok.span)
        if tok.kind == "ENUM_KW":
            return self._parse_enum_type()
        if tok.kind == "IDENT":
            self._advance()
            return DomainRef(name=tok.value, span=tok.span)
        raise ParseError(f"Expected scalar type, got {tok.kind}({tok.value!r})", tok.span)

    def _parse_enum_type(self) -> EnumType:
        tok = self._expect("ENUM_KW", "'enum'")
        self._expect("LBRACKET", "'['")
        members: list[str] = [self._expect("IDENT", "enum member").value]
        while self._match("COMMA"):
            members.append(self._expect("IDENT", "enum member").value)
        self._expect("RBRACKET", "']'")
        return EnumType(members=tuple(members), span=tok.span)

    def _parse_bound_val(self) -> BoundVal:
        if self._check("MINUS") or self._check("INT"):
            return self._parse_signed_int()
        return self._expect("IDENT", "integer bound or constant name").value

    def _parse_signed_int(self) -> int:
        neg = self._match("MINUS") is not None
        num_tok = self._expect("INT", "integer literal")
        val = int(num_tok.value)
        return -val if neg else val

    def _parse_init_expr(self) -> Expr:
        tok = self._peek()
        if tok.kind == "MINUS":
            self._advance()
            num_tok = self._expect("INT", "integer literal after '-'")
            return IntLit(value=-int(num_tok.value), span=tok.span)
        if tok.kind == "INT":
            self._advance()
            return IntLit(value=int(tok.value), span=tok.span)
        if tok.kind == "TRUE":
            self._advance()
            return BoolLit(value=True, span=tok.span)
        if tok.kind == "FALSE":
            self._advance()
            return BoolLit(value=False, span=tok.span)
        if tok.kind == "IDENT":
            self._advance()
            return Ident(name=tok.value, span=tok.span)
        if tok.kind == "LBRACE":
            return self._parse_set_literal()
        if tok.kind == "LBRACKET":
            return self._parse_list_literal()
        raise ParseError(f"Expected constant initializer expression, got {tok.kind}({tok.value!r})", tok.span)

    def _parse_properties(self) -> tuple[PropertyDecl, ...]:
        self._expect("PROPERTIES", "'properties'")
        self._expect("COLON", "':'")
        self._expect("NEWLINE", "newline")
        self._expect("INDENT", "2-space indent under 'properties:'")

        props: list[PropertyDecl] = []
        while not self._check("DEDENT"):
            dash = self._expect("MINUS", "'-' bullet starting property")
            temporal = self._parse_temporal_kw()
            self._expect("LPAREN", "'('")
            expr = self._parse_bool_expr()
            self._expect("RPAREN", "')'")
            self._expect("NEWLINE", "newline")
            props.append(PropertyDecl(temporal=temporal, expr=expr, span=dash.span))

        if not props:
            raise ParseError("'properties:' block requires at least one property", self._peek().span)
        self._expect("DEDENT", "dedent after 'properties:' block")
        return tuple(props)

    def _parse_temporal_kw(self) -> TemporalOp:
        tok = self._peek()
        if tok.kind == "ALWAYS":
            self._advance()
            if self._match("EVENTUALLY"):
                return "always eventually"
            return "always"
        if tok.kind == "EVENTUALLY":
            self._advance()
            if self._match("ALWAYS"):
                return "eventually always"
            return "eventually"
        if tok.kind == "NEVER":
            self._advance()
            return "never"
        raise ParseError(f"Expected temporal keyword, got {tok.kind}({tok.value!r})", tok.span)

    def _parse_actions(self) -> tuple[ActionDecl, ...]:
        actions: list[ActionDecl] = []
        while self._check("DECORATOR") or self._check("ACTION"):
            actions.append(self._parse_action())
        if not actions:
            raise ParseError("Specification requires at least one action", self._peek().span)
        return tuple(actions)

    def _parse_action(self) -> ActionDecl:
        decorators: list[Decorator] = []
        while self._check("DECORATOR"):
            dec_tok = self._advance()
            self._expect("NEWLINE", "newline after decorator")
            decorators.append(dec_tok.value)  # type: ignore[arg-type]

        act_tok = self._expect("ACTION", "'action'")
        name_tok = self._expect("IDENT", "action identifier")
        self._expect("LPAREN", "'('")
        params = self._parse_param_list() if not self._check("RPAREN") else ()
        self._expect("RPAREN", "')'")
        self._expect("COLON", "':'")
        self._expect("NEWLINE", "newline")
        self._expect("INDENT", "2-space indent inside action body")

        requires: list[RequireClause] = []
        while self._check("REQUIRE"):
            req_tok = self._advance()
            self._expect("LPAREN", "'('")
            cond = self._parse_bool_expr()
            self._expect("RPAREN", "')'")
            self._expect("NEWLINE", "newline")
            requires.append(RequireClause(expr=cond, span=req_tok.span))

        self._expect("MUTATES", "'mutates'")
        self._expect("COLON", "':'")
        self._expect("NEWLINE", "newline")
        self._expect("INDENT", "4-space indent inside 'mutates:'")

        mutates: list[Assignment] = []
        while not self._check("DEDENT"):
            target_tok = self._expect("IDENT", "target state variable")
            self._expect("EQ", "'='")
            if self._match("ANY_IN"):
                self._expect("LPAREN", "'('")
                val = self._parse_set_expr()
                self._expect("RPAREN", "')'")
                is_any_in = True
            else:
                val = self._parse_bool_expr()
                is_any_in = False
            self._expect("NEWLINE", "newline")
            mutates.append(
                Assignment(target=target_tok.value, value=val, is_any_in=is_any_in, span=target_tok.span)
            )
        if not mutates:
            raise ParseError("'mutates:' block requires at least one assignment", self._peek().span)

        self._expect("DEDENT", "dedent after 'mutates:'")
        self._expect("DEDENT", "dedent after action body")
        return ActionDecl(
            name=name_tok.value,
            decorators=tuple(decorators),
            params=params,
            requires=tuple(requires),
            mutates=tuple(mutates),
            span=act_tok.span,
        )

    def _parse_param_list(self) -> tuple[ParamDecl, ...]:
        params: list[ParamDecl] = [self._parse_param()]
        while self._match("COMMA"):
            params.append(self._parse_param())
        return tuple(params)

    def _parse_param(self) -> ParamDecl:
        name_tok = self._expect("IDENT", "parameter identifier")
        self._expect("COLON", "':'")
        t = self._parse_scalar_type()
        return ParamDecl(name=name_tok.value, type_ann=t, span=name_tok.span)

    def _parse_bool_expr(self) -> Expr:
        left = self._parse_bool_or()
        if op_tok := self._match("IMPLIES"):
            right = self._parse_bool_expr()
            return BinaryOp(op=op_tok.value, left=left, right=right, span=op_tok.span)
        return left

    def _parse_bool_or(self) -> Expr:
        node = self._parse_bool_and()
        while op_tok := self._match("OR"):
            right = self._parse_bool_and()
            node = BinaryOp(op=op_tok.value, left=node, right=right, span=op_tok.span)
        return node

    def _parse_bool_and(self) -> Expr:
        node = self._parse_bool_not()
        while op_tok := self._match("AND"):
            right = self._parse_bool_not()
            node = BinaryOp(op=op_tok.value, left=node, right=right, span=op_tok.span)
        return node

    def _parse_bool_not(self) -> Expr:
        if op_tok := self._match("NOT"):
            return UnaryOp(op="not", operand=self._parse_bool_not(), span=op_tok.span)
        return self._parse_rel_expr()

    def _parse_rel_expr(self) -> Expr:
        left = self._parse_add_expr()
        if self._peek().kind in REL_OP_KINDS:
            op_tok = self._advance()
            right = self._parse_add_expr()
            return BinaryOp(op=op_tok.value, left=left, right=right, span=op_tok.span)
        return left

    def _parse_add_expr(self) -> Expr:
        node = self._parse_mul_expr()
        while self._peek().kind in ("PLUS", "MINUS", "UNION"):
            op_tok = self._advance()
            right = self._parse_mul_expr()
            node = BinaryOp(op=op_tok.value, left=node, right=right, span=op_tok.span)
        return node

    def _parse_mul_expr(self) -> Expr:
        node = self._parse_unary_expr()
        while self._peek().kind in ("STAR", "SLASH", "PERCENT", "INTERSECT"):
            op_tok = self._advance()
            right = self._parse_unary_expr()
            node = BinaryOp(op=op_tok.value, left=node, right=right, span=op_tok.span)
        return node

    def _parse_unary_expr(self) -> Expr:
        if op_tok := self._match("MINUS"):
            return UnaryOp(op="-", operand=self._parse_unary_expr(), span=op_tok.span)
        return self._parse_primary()

    def _parse_primary(self) -> Expr:
        tok = self._peek()
        if tok.kind == "INT":
            self._advance()
            return IntLit(value=int(tok.value), span=tok.span)
        if tok.kind == "TRUE":
            self._advance()
            return BoolLit(value=True, span=tok.span)
        if tok.kind == "FALSE":
            self._advance()
            return BoolLit(value=False, span=tok.span)
        if tok.kind == "IDENT":
            self._advance()
            return Ident(name=tok.value, span=tok.span)
        if tok.kind == "SIZE":
            self._advance()
            self._expect("LPAREN", "'(' after 'size'")
            arg = self._parse_add_expr()
            self._expect("RPAREN", "')'")
            return SizeCall(arg=arg, span=tok.span)
        if tok.kind == "LBRACE":
            return self._parse_set_literal()
        if tok.kind == "LBRACKET":
            return self._parse_list_literal()
        if tok.kind == "LPAREN":
            self._advance()
            inner = self._parse_bool_expr()
            self._expect("RPAREN", "')'")
            return inner
        raise ParseError(f"Expected expression, got {tok.kind}({tok.value!r})", tok.span)

    def _parse_set_expr(self) -> Expr:
        node = self._parse_set_term()
        while self._peek().kind in ("UNION", "MINUS"):
            op_tok = self._advance()
            right = self._parse_set_term()
            node = BinaryOp(op=op_tok.value, left=node, right=right, span=op_tok.span)
        return node

    def _parse_set_term(self) -> Expr:
        node = self._parse_set_atom()
        while op_tok := self._match("INTERSECT"):
            right = self._parse_set_atom()
            node = BinaryOp(op=op_tok.value, left=node, right=right, span=op_tok.span)
        return node

    def _parse_set_atom(self) -> Expr:
        tok = self._peek()
        if tok.kind == "IDENT":
            self._advance()
            return Ident(name=tok.value, span=tok.span)
        if tok.kind == "LBRACE":
            return self._parse_set_literal()
        if tok.kind == "LPAREN":
            self._advance()
            inner = self._parse_set_expr()
            self._expect("RPAREN", "')'")
            return inner
        raise ParseError(f"Expected set expression inside 'any_in(...)', got {tok.kind}({tok.value!r})", tok.span)

    def _parse_set_literal(self) -> SetLit:
        tok = self._expect("LBRACE", "'{'")
        if self._match("RBRACE"):
            return SetLit(elements=(), span=tok.span)
        elems: list[Expr] = [self._parse_add_expr()]
        while self._match("COMMA"):
            elems.append(self._parse_add_expr())
        self._expect("RBRACE", "'}'")
        return SetLit(elements=tuple(elems), span=tok.span)

    def _parse_list_literal(self) -> ListLit:
        tok = self._expect("LBRACKET", "'['")
        if self._match("RBRACKET"):
            return ListLit(elements=(), span=tok.span)
        elems: list[Expr] = [self._parse_add_expr()]
        while self._match("COMMA"):
            elems.append(self._parse_add_expr())
        self._expect("RBRACKET", "']'")
        return ListLit(elements=tuple(elems), span=tok.span)


def parse(source: str) -> Spec:
    """Parse a TLA-J v1.0 specification string into an AST."""
    return Parser(tokenize(source)).parse_spec()
