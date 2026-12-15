"""List, explain or run named checks from a checkout or exported source tree.

Use a full case ID (e.g. clean:nf), or combine --mode, --group and --case.
For fixtures and audits first build the imports with Lake as in CI. The runner
never checks out a revision; only explicit git cases test Git installation.

Inside a single existing Lake environment, run --fixtures-json accepts exactly
the publication planner's fixture and compile-only benchmark paths in order.
"""
import argparse
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys
from time import monotonic

from test_catalog import ROOT, inventory

DETAILS = {
    "fixture": "Elaborate in its own Lean process; build the listed imports first.",
    "benchmark": "Elaborate the benchmark in its own Lean process, without running main.",
    "measure": "Run the documented benchmark sample with its fixed arguments.",
    "clean": "Export a local library and check an isolated clean build and its artifacts.",
    "host": "Check host-selected providers against a local export, including a clean build.",
    "external": "Build all FutureConsumer modules together against a fresh source export.",
    "git": "Check the installed revision and artifacts of a pinned Git dependency.",
    "source": "Run the machine's own source script without --full.",
    "machine": "Run the machine's repository build and audit script; external proofs are opt-in.",
    "tool": "Run a source check without building Lean.",
    "audit": "Run a local public audit. Build the library first; no baseline is fetched.",
    "ci": "Inventory only: the full workflow provides the required checkout, tools or baseline.",
}


def select_fixture_plan(rows, paths, options):
    """Resolve only complete, known compile paths, without widening the plan."""
    if (options.action != "run" or options.ids or options.mode or options.group
            or options.case or options.git_ref or options.dependency_cache):
        raise ValueError("--fixtures-json is for run without other case selectors or consumer options")
    if not isinstance(paths, list) or not paths or not all(isinstance(path, str) and path for path in paths):
        raise ValueError("--fixtures-json requires a nonempty JSON list of fixture paths")
    if len(paths) != len(set(paths)):
        raise ValueError("--fixtures-json contains duplicate fixture paths")
    compile_rows = {row["path"]: row for row in rows if row["mode"] in ("fixture", "benchmark")}
    missing = set(paths) - compile_rows.keys()
    if missing:
        raise ValueError(f"Unknown fixture or benchmark path: {', '.join(sorted(missing))}")
    return [{**compile_rows[path], "reason": "publication fixture path"} for path in paths]


def select(rows, options):
    """Union within one filter, intersection between filters. Never widen a miss."""
    if options.fixtures_json is not None:
        return select_fixture_plan(rows, options.fixtures_json, options)
    filters = [("id", options.ids), ("mode", options.mode), ("group", options.group),
               ("name", options.case)]
    active = [(key, set(values)) for key, values in filters if values]
    if options.action == "run" and not active:
        raise ValueError("run requires a case ID, --case, --group or --mode")
    selected = [{**row, "reason": ", ".join(f"{key}={row[key]}" for key, _ in active)
                 or "all catalog entries"}
                for row in rows if all(row[key] in values for key, values in active)]
    for key, values in active:
        missing = values - {row[key] for row in selected}
        if missing:
            raise ValueError(f"No matching {key}: {', '.join(sorted(missing))}; see list")
    if not selected:
        raise ValueError("No matching cases")
    if options.action == "run":
        pinned = any(row["mode"] == "git" for row in selected)
        if pinned and "git" not in options.mode and not options.ids:
            raise ValueError("Selection includes Git installs. Specify --mode clean or --mode git")
        if pinned and not options.git_ref:
            raise ValueError("Git cases require --git-ref with a full commit SHA")
        if options.git_ref and not pinned:
            raise ValueError("--git-ref requires a selected git case")
    return selected


def commands(row, options):
    """Return argv vectors, never a shell program. A consumer is always named."""
    name, mode, path = row["name"], row["mode"], row["path"]
    if mode in ("host", "git", "clean", "external"):
        args = ["python3", path] if mode == "external" else [
            "python3", ".github/ci/check_consumers.py", "--group", row["group"], "--case", name]
        if options.dependency_cache:
            args.extend(["--dependency-cache", str(options.dependency_cache.resolve())])
        if mode == "git":
            args.extend(["--git-ref", options.git_ref or "<40-hex-commit>"])
            if options.git_url:
                args.extend(["--git-url", options.git_url])
        return [args]
    if mode in ("fixture", "benchmark"):
        if options.fixtures_json is not None:
            return [["lean", path]]
        result = [["lake", "env", "lean", path]]
        if mode == "fixture":
            from check_forbidden_imports import GUARDED
            if path in GUARDED:
                result.append(["lake", "env", "python3", ".github/ci/check_forbidden_imports.py", "--mutant-only",
                               "--fixture", path])
        return result
    if mode == "measure":
        return [["lake", "env", "lean", "-j1", "-M1536", "--run", path, *row["args"]]]
    if mode in ("source", "machine"):
        return [["bash", "--", path] + (["--full"] if mode == "machine" else [])]
    if mode == "tool":
        return [["python3", path] + (["--check"] if name == "foundation" else [])]
    if mode == "audit":
        args = {
            "ownership": ["lean", "--run", path],
            "ownership-fixtures": ["bash", path],
            "contract-fixtures": ["python3", path],
            "contracts": ["python3", path, "--baseline-if-available",
                          ".lake/reports/baseline/public-contracts.json", "--report-only-diff"],
        }
        return [["lake", "env", *args[name]]]
    if mode == "ci":
        return []
    raise ValueError(f"Unknown execution mode: {mode}")


def run_command(argv, label, options):
    print(f"[{label}] {shlex.join(argv)}", file=sys.stderr, flush=True)
    try:
        code = subprocess.run(argv, cwd=ROOT, stdout=sys.stderr if options.json else None).returncode
    except OSError as exc:
        return None, str(exc)
    return code, f"Exited with status {code}" if code else None


def batch_guards(rows, options, failed):
    """The guard helper builds the source graph once and isolates each probe."""
    from check_forbidden_imports import GUARDED

    guarded = [row for row in rows if row["status"] == "pass" and row["path"] in GUARDED]
    if not guarded:
        return
    if options.fail_fast and failed:
        for row in guarded:
            row.update(status="skipped", detail="Lean passed; import guards not run after an earlier failure")
        return
    argv = ["python3", ".github/ci/check_forbidden_imports.py", "--mutant-only", "--fixtures-json",
            json.dumps([row["path"] for row in guarded])]
    code, error = run_command(argv, "fixture import guards", options)
    for row in guarded:
        # A failed shared check cannot certify any case in the batch. Its
        # terminal output identifies the active probe and failure diagnostic.
        row["commands"].append(argv)
        if error:
            row.update(status="fail", returncode=code, failed_command=argv,
                       detail=f"Batched import guards did not complete: {error}")


def execute(rows, options):
    """Record unsuccessful launches and all unattempted selected cases."""
    build_support = ["lake", "build", "OTAxiomCheck"]
    support = None
    failed = False
    for row in rows:
        row.update(status="skipped", attempted=False, returncode=None)
        if not row["commands"]:
            row["detail"] = DETAILS["ci"]
            continue
        if failed and options.fail_fast:
            row["detail"] = "Stopped after earlier failure (--fail-fast)"
            continue
        if row["mode"] == "fixture" and "OTAxiomCheck" in row["imports"]:
            if support is False:
                row["detail"] = "Fixture support build failed"
                continue
            if support is None:
                row["commands"].insert(0, build_support)
        start = monotonic()
        row["attempted"] = True
        for argv in row["commands"]:
            code, error = run_command(argv, row["id"], options)
            if argv == build_support:
                support = not error
            row["returncode"] = code
            if error:
                row.update(status="fail", detail=error, failed_command=argv)
                break
        else:
            row.update(status="pass")
        row["seconds"] = round(monotonic() - start, 3)
        failed |= row["status"] == "fail"
    if options.fixtures_json is not None:
        batch_guards(rows, options, failed)


def report(rows, options):
    counts = {"selected": len(rows)}
    if options.action == "run":
        counts["attempted"] = sum(row["attempted"] for row in rows)
        for status in ("pass", "fail", "skipped"):
            counts[status] = sum(row["status"] == status for row in rows)
    result = dict(action=options.action, cases=rows, summary=counts)
    payload = json.dumps(result, indent=2, sort_keys=True)
    if options.report:
        options.report.write_text(payload + "\n", encoding="utf-8")
    if options.json:
        print(payload)
    else:
        for row in rows:
            label = row.get("status", row["group"])
            print(f"{row['id']} [{label}] {row['path']} ({row['reason']})")
            if options.action == "explain":
                print(" ", DETAILS[row["mode"]])
                if row["imports"]:
                    print("  imports:", ", ".join(row["imports"]))
                for argv in row["commands"]:
                    print(" ", shlex.join(argv))
            if "detail" in row:
                print(" ", row["detail"])
            if "failed_command" in row:
                print("  failed:", shlex.join(row["failed_command"]))
        print(" ".join(f"{key}={value}" for key, value in counts.items()))
    return int(bool(counts.get("fail") or counts.get("skipped")))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["list", "explain", "run"])
    parser.add_argument("ids", nargs="*", help="exact case IDs from list")
    for key in ["mode", "group", "case"]:
        parser.add_argument("--" + key, action="append", default=[], help=f"exact {key} (repeatable)")
    parser.add_argument("--fixtures-json",
                        help="run the JSON publication fixture plan from inside lake env")
    parser.add_argument("--json", action="store_true", help="emit only the JSON report on stdout")
    parser.add_argument("--report", type=Path, help="also write the JSON report to this file")
    parser.add_argument("--fail-fast", action="store_true", help="mark remaining tests skipped on failure")
    parser.add_argument("--dependency-cache", type=Path)
    parser.add_argument("--git-ref", help="full lowercase commit hash, required to run Git cases")
    parser.add_argument("--git-url", help="repository for the pinned Git case")
    options = parser.parse_intermixed_args(argv)
    if options.fixtures_json is not None:
        try:
            options.fixtures_json = json.loads(options.fixtures_json)
        except json.JSONDecodeError as exc:
            parser.error(f"invalid --fixtures-json: {exc}")
        if options.fixtures_json is None:
            parser.error("--fixtures-json requires a nonempty JSON list of fixture paths")
    if options.git_ref is not None and not re.fullmatch(r"[0-9a-f]{40}", options.git_ref):
        parser.error("--git-ref must be a full commit SHA")
    if options.git_url and not options.git_ref:
        parser.error("--git-url requires --git-ref")
    if options.dependency_cache and not options.dependency_cache.is_dir():
        parser.error("--dependency-cache must be an existing directory")
    try:
        rows = select(inventory(), options)
        if options.action != "list":
            for row in rows:
                row["commands"] = commands(row, options)
        if options.action == "run":
            execute(rows, options)
        return report(rows, options)
    except (ValueError, OSError, ImportError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    sys.exit(main())
