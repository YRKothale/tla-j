"""TLA-J v1.0 reference kernel (Phase I Verification + Phase II Runtime ECL)."""

from .checker import CheckedSpec, CheckError, CheckWarning, check
from .compiler_tla import compile_to_tlaplus, compile_to_tlc_cfg
from .ecl import (
    AuditEntry,
    DirichletMDPShield,
    ExecutionControlLayer,
    ExecutionDecision,
    TwoPhaseLockManager,
)
from .mcp_proxy import MCPGatekeeperProxy
from .parser import ParseError, parse

__all__ = [
    "AuditEntry",
    "CheckedSpec",
    "CheckError",
    "CheckWarning",
    "DirichletMDPShield",
    "ExecutionControlLayer",
    "ExecutionDecision",
    "MCPGatekeeperProxy",
    "ParseError",
    "TwoPhaseLockManager",
    "check",
    "compile_to_tlaplus",
    "compile_to_tlc_cfg",
    "parse",
]
