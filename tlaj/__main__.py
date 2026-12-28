"""CLI entrypoint for TLA-J v1.0 (`check`, `compile`, `verify`)."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from .checker import CheckError, check
from .compiler_tla import compile_to_tlaplus, compile_to_tlc_cfg
from .parser import ParseError, parse


def _load_checked(spec_file: Path):
    if not spec_file.is_file():
        print(f"Error: file not found: {spec_file}", file=sys.stderr)
        return None, 2
    source = spec_file.read_text(encoding="utf-8")
    try:
        return check(parse(source)), 0
    except (ParseError, CheckError) as exc:
        print(str(exc), file=sys.stderr)
        return None, 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="tlaj", description="TLA-J v1.0 reference verification toolchain")
    sub = parser.add_subparsers(dest="command", required=True)

    check_cmd = sub.add_parser("check", help="Parse and statically type/bound-check a .tlaj spec")
    check_cmd.add_argument("spec_file", type=Path, help="Path to a .tlaj specification")

    comp_cmd = sub.add_parser("compile", help="Emit a trusted TLA+ module (+ optional TLC .cfg)")
    comp_cmd.add_argument("spec_file", type=Path, help="Path to a .tlaj specification")
    comp_cmd.add_argument("-m", "--module", default="TLAJSpec", help="TLA+ module name")
    comp_cmd.add_argument("-o", "--out", type=Path, help="Output .tla file path (prints to stdout if omitted)")
    comp_cmd.add_argument("--cfg", action="store_true", help="Also emit matching .cfg file next to --out")

    ver_cmd = sub.add_parser("verify", help="Run QF-SMT BMC, lasso liveness, mutation guard, and MCS extraction")
    ver_cmd.add_argument("spec_file", type=Path, help="Path to a .tlaj specification")
    ver_cmd.add_argument("-k", "--horizon", type=int, default=6, help="BMC horizon k (default: 6)")
    ver_cmd.add_argument("--no-mutation", action="store_true", help="Skip §4.4 anti-vacuity mutation guard")
    ver_cmd.add_argument("--json", action="store_true", help="Emit full machine-readable JSON/ITF report")

    sub.add_parser("demo", help="Run the PO-8842 Unverified vs. TLA-J ECL 4-scenario SQLite chaos suite")

    args = parser.parse_args(argv)

    if args.command == "demo":
        repo_root = Path(__file__).resolve().parent.parent
        examples_dir = repo_root / "examples"
        if str(examples_dir) not in sys.path:
            sys.path.insert(0, str(examples_dir))
        import po_8842_chaos  # type: ignore[import-not-found]

        outcomes = po_8842_chaos.run_chaos_suite(verbose=True)
        return 0 if all(not o.ecl_breached for o in outcomes) else 1

    checked, rc = _load_checked(args.spec_file)
    if checked is None:
        return rc

    if args.command == "check":
        print(f"OK: {args.spec_file}")
        print(f"  Variables:         {len(checked.var_types)} ({', '.join(checked.var_types)})")
        print(f"  Properties:        {len(checked.spec.properties)}")
        print(f"  Actions:           {len(checked.actions)}")
        print(f"  State space bound: {checked.total_state_space():,}")
        for name, act in checked.actions.items():
            decs = " ".join(act.decl.decorators) or "(none)"
            reads = ", ".join(sorted(act.read_set)) or "-"
            writes = ", ".join(sorted(act.write_set)) or "-"
            frame = ", ".join(sorted(act.frame_vars)) or "-"
            print(f"  Action {name} [{decs}]: R={{{reads}}} W={{{writes}}} Frame={{{frame}}}")
        for w in checked.warnings:
            print(f"  {w}")
        return 0

    if args.command == "compile":
        tla_src = compile_to_tlaplus(checked, module_name=args.module)
        if args.out:
            args.out.write_text(tla_src, encoding="utf-8")
            print(f"Wrote {args.out}")
            if args.cfg:
                cfg_path = args.out.with_suffix(".cfg")
                cfg_path.write_text(compile_to_tlc_cfg(checked), encoding="utf-8")
                print(f"Wrote {cfg_path}")
        else:
            print(tla_src, end="")
        return 0

    if args.command == "verify":
        from .compiler_z3 import VerifierError, verify_spec

        try:
            report = verify_spec(
                checked,
                k=args.horizon,
                run_mutation_guard=not args.no_mutation,
            )
        except VerifierError as exc:
            print(f"Error: {exc}", file=sys.stderr)
            return 2

        if args.json:
            print(json.dumps(report.to_dict(), indent=2))
            return 0 if report.passed else 1

        verdict = "PROVED" if report.passed else "FAIL"
        print(f"{verdict}: {args.spec_file} (k={report.k}, {report.total_elapsed_ms:.1f} ms)")
        print(f"  [TypeOK] {report.typeok_result.status} ({report.typeok_result.elapsed_ms:.1f} ms)")
        for r in report.property_results:
            print(f"  [L{r.line:>2}] {r.status:<8} {r.property_str} ({r.elapsed_ms:.1f} ms)")
            if r.repair_record:
                if r.repair_record.trace:
                    print("        Counterexample trace:")
                    for st in r.repair_record.trace:
                        act_tag = f" --{st.action}({st.params})-->" if st.action else "  init:"
                        print(f"          [{st.index}]{act_tag} {st.state}")
                if r.repair_record.mcs:
                    print("        Minimal Correction Subset (MCS):")
                    for item in r.repair_record.mcs:
                        print(f"          * L{item.line} [{item.kind}] {item.clause}")
                        print(f"            {item.diagnosis}")

        if report.unreachable_actions:
            print(f"  [Reachability] FAIL: unreachable actions: {', '.join(report.unreachable_actions)}")
            for rec in report.dead_action_records:
                for item in rec.mcs:
                    print(f"    * L{item.line} [{item.kind}] {item.clause} -> {item.diagnosis}")

        if report.mutation_results:
            print("  [Mutation Guard §4.4]")
            for m in report.mutation_results:
                tag = "PASS" if m.passed else "FAIL"
                detail = f"killed: {m.killing_mutant}" if m.killing_mutant else m.reason
                print(f"    - [L{m.line:>2}] {tag}: {m.property_str} ({detail})")

        return 0 if report.passed else 1

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
