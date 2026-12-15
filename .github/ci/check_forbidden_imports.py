"""Replay scoped Lean import guards on their actual fixture and an in-memory mutant.

After building the fixture dependencies: lake env python3 .github/ci/check_forbidden_imports.py
No Git metadata, generated .lean file or global warning flag is required.
"""
import argparse
import json
from pathlib import Path
import subprocess

from library_graph import closure, graph, imports, forbidden_packages

ROOT = Path(__file__).resolve().parents[2]
GUARDED = (
    ".github/tests/Arithmetic/OmegaZF.lean",
    ".github/tests/Logic/ExpandedNames.lean",
    ".github/tests/RegisterMachine/NativeWalk.lean",
    ".github/tests/SetTheory/ClassModelUniverses.lean",
    ".github/tests/SetTheory/DefinableUniverses.lean",
    ".github/tests/SetTheory/DependentChoice.lean",
    ".github/tests/SetTheory/LocalDefinableGraphs.lean",
    ".github/tests/SetTheory/MembershipGraphLaws.lean",
    ".github/tests/SetTheory/RankTrace.lean",
    ".github/tests/Theory/ORearPredicateErasure.lean",
    ".github/tests/Theory/ORearSchematicHull.lean",
    ".github/tests/Theory/ORearUnification.lean",
)
GUARD = "set_option warningAsError true in\nassert_not_imported "


def negative_twin(source, edges):
    """Keep the import header intact. Add an actually imported name to the same command."""
    if source.count(GUARD) != 1:
        raise ValueError("expected one scoped, fatal assert_not_imported")
    direct = set(imports(source))
    reachable = closure(edges, direct)
    if violations := forbidden_packages(source, reachable):
        raise ValueError(f"forbidden package dependencies: {violations}")
    candidates = reachable.intersection(edges)
    if not candidates:
        raise ValueError("expected an OpenTuring import to use as a negative control")
    target = min((candidates - direct) or candidates)
    return target, source.replace(GUARD, GUARD + target + " ", 1)


def check_lean(source, target=None):
    result = subprocess.run(["lean", "--stdin", "--json"], cwd=ROOT, input=source,
                            capture_output=True, text=True)
    if target is None:
        if result.returncode == 0:
            return
    elif result.returncode == 1:
        errors = [msg["data"] for msg in map(json.loads, result.stdout.splitlines())
                  if msg["severity"] == "error"]
        if len(errors) == 1 and errors[0].startswith(
            f"the module '{target}' is (transitively) imported via\n"
        ):
            return
    expected = f"only the import error for {target}" if target else "success"
    raise RuntimeError(f"expected {expected}, got exit {result.returncode}:\n"
                       f"{result.stdout}{result.stderr}")


def check(selected, *, mutant_only=False):
    cases = [path for path in GUARDED if selected is None or path in selected]
    if not cases:
        return
    edges = graph(ROOT)
    for path in cases:
        print(f"Checking {path}", flush=True)
        source = (ROOT / path).read_text()
        target, twin = negative_twin(source, edges)
        if not mutant_only:
            check_lean(source)
        check_lean(twin, target)
        print(f"  passed; negative control rejected forbidden import {target}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutant-only", action="store_true",
                        help="suite runner only: originals already passed in the same environment")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--fixture", action="append", choices=GUARDED)
    group.add_argument("--fixtures-json", type=json.loads)
    args = parser.parse_args()
    selected = args.fixture if args.fixture is not None else args.fixtures_json
    if selected is not None and not (isinstance(selected, list) and all(isinstance(p, str) for p in selected)):
        parser.error("expected a JSON list of fixture paths")
    check(selected, mutant_only=args.mutant_only)
