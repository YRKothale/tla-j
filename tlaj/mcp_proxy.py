"""Model Context Protocol (MCP) JSON-RPC 2.0 Tool-Interception Proxy for TLA-J ECL.

Exposes verified TLA-J actions as schema-bounded MCP tools (`tools/list`, `tools/call`)
and routes every invocation through `ExecutionControlLayer.propose(...)` before any
downstream API or database side effect can fire.
"""

from __future__ import annotations

import json
import sys
from typing import Any, Optional

from .checker import RBool, REnum, RInt, RScalar
from .ecl import ExecutionControlLayer

MCP_PROTOCOL_VERSION = "2026-07-28"


def _scalar_to_json_schema(t: RScalar) -> dict[str, Any]:
    if isinstance(t, RBool):
        return {"type": "boolean"}
    if isinstance(t, RInt):
        return {"type": "integer", "minimum": t.low, "maximum": t.high}
    if isinstance(t, REnum):
        return {"type": "string", "enum": list(t.members)}
    raise TypeError(f"Unsupported scalar parameter type: {t}")


class MCPGatekeeperProxy:
    """JSON-RPC 2.0 / MCP server facade guarding concrete tools via an ECL instance."""

    def __init__(self, ecl: ExecutionControlLayer, server_name: str = "tla-j-ecl-mcp") -> None:
        self.ecl = ecl
        self.server_name = server_name

    def list_tools(self) -> list[dict[str, Any]]:
        tools: list[dict[str, Any]] = []
        for aname, act in self.ecl.checked.actions.items():
            if aname not in self.ecl.tool_handlers:
                continue
            props = {
                p.name: _scalar_to_json_schema(act.param_types[p.name])
                for p in act.decl.params
            }
            decs = " ".join(act.decl.decorators)
            desc = f"TLA-J verified action '{aname}'"
            if decs:
                desc += f" [{decs}]"
            tools.append(
                {
                    "name": aname,
                    "description": desc,
                    "inputSchema": {
                        "type": "object",
                        "properties": props,
                        "required": [p.name for p in act.decl.params],
                        "additionalProperties": False,
                    },
                }
            )
        return tools

    def call_tool(
        self,
        name: str,
        arguments: Optional[dict[str, Any]] = None,
        caller: str = "mcp-client",
    ) -> dict[str, Any]:
        decision = self.ecl.propose(name, arguments or {}, caller=caller)
        payload = decision.to_dict()
        if decision.allowed:
            payload["result"] = decision.tool_result
            return {
                "content": [{"type": "text", "text": json.dumps(payload)}],
                "structuredContent": payload,
                "isError": False,
            }
        return {
            "content": [{"type": "text", "text": json.dumps(payload)}],
            "structuredContent": payload,
            "isError": True,
        }

    def handle_jsonrpc(self, request: dict[str, Any], caller: str = "mcp-client") -> dict[str, Any]:
        req_id = request.get("id")
        method = request.get("method")
        params = request.get("params") or {}

        if request.get("jsonrpc") != "2.0" or not isinstance(method, str):
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "error": {"code": -32600, "message": "Invalid JSON-RPC 2.0 request"},
            }

        if method == "initialize":
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {
                    "protocolVersion": MCP_PROTOCOL_VERSION,
                    "serverInfo": {"name": self.server_name, "version": "0.3.0"},
                    "capabilities": {"tools": {"listChanged": False}},
                },
            }

        if method == "tools/list":
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {"tools": self.list_tools()},
            }

        if method == "tools/call":
            tname = params.get("name")
            targs = params.get("arguments", {})
            if not isinstance(tname, str) or not isinstance(targs, dict):
                return {
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "error": {"code": -32602, "message": "tools/call requires string 'name' and object 'arguments'"},
                }
            res = self.call_tool(tname, targs, caller=caller)
            return {"jsonrpc": "2.0", "id": req_id, "result": res}

        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "error": {"code": -32601, "message": f"Method not found: {method}"},
        }

    def serve_stdio(self) -> None:
        """Run a line-delimited JSON-RPC 2.0 MCP loop over stdin/stdout."""
        for line in sys.stdin:
            line = line.strip()
            if not line:
                continue
            try:
                req = json.loads(line)
                resp = self.handle_jsonrpc(req)
            except Exception as exc:
                resp = {
                    "jsonrpc": "2.0",
                    "id": None,
                    "error": {"code": -32700, "message": f"Parse error: {exc}"},
                }
            sys.stdout.write(json.dumps(resp) + "\n")
            sys.stdout.flush()
