"""Validate the textual Lean axiom audit for a Comparator project.

Canonical source: .github/audit/check_comparator_audit.py. The machine-local
scripts/check_audit.py copies are generated verbatim so standalone packages
do not need a checkout of OpenTuring to run their own audits.
"""

import argparse
import json
from pathlib import Path
import re
import sys


_NAME = re.compile(r"[^\s,\[\]]+")
_COMMAND = re.compile(r"\s*#print[ \t]+axioms\b(?P<arguments>.*)")
_ARGUMENT = re.compile(r"[ \t]+(?P<decl>\S+)(?:[ \t]+--.*)?[ \t]*")
_REPORT_START = re.compile(
    r"[ \t]*'(?P<decl>\S+)'[ \t]+(?P<message>depends on axioms.*|does not depend.*)"
)
_DEPENDENCIES = re.compile(r"depends on axioms:[ \t]*\[(?P<axioms>[^\[\]]+)\]")


def _names(values, label):
    if not isinstance(values, list) or any(
        not isinstance(name, str) or not _NAME.fullmatch(name) for name in values
    ):
        raise ValueError(f"{label} must be an array of names")
    if len(set(values)) != len(values):
        raise ValueError(f"{label} contains duplicate names")
    return set(values)


def _audit_targets(source):
    """Read the single-line #print axioms commands used by these audits."""
    targets = set()
    for number, line in enumerate(source.splitlines(), start=1):
        if not (command := _COMMAND.fullmatch(line)):
            continue
        argument = _ARGUMENT.fullmatch(command["arguments"])
        if argument is None or not _NAME.fullmatch(argument["decl"]):
            raise ValueError(f"Malformed #print axioms command at Audit.lean:{number}")
        name = argument["decl"]
        if name in targets:
            raise ValueError(f"Duplicate #print axioms command for {name}")
        targets.add(name)
    return targets


def _audit_reports(output):
    reports = {}
    for line in output.splitlines():
        if not (record := _REPORT_START.fullmatch(line)):
            continue
        name, message = record["decl"], record["message"].rstrip()
        if name in reports:
            raise ValueError(f"Duplicate axiom report for {name}")
        if message == "does not depend on any axioms":
            reports[name] = set()
        elif dependencies := _DEPENDENCIES.fullmatch(message):
            reports[name] = _names(
                [axiom.strip() for axiom in dependencies["axioms"].split(",")],
                f"Axiom report for {name}",
            )
        else:
            raise ValueError(f"Malformed axiom report for {name}: {message}")
    return reports


def validate(config, source, output):
    """Check comparator policy, audit coverage, and all reported dependencies."""
    if not isinstance(config, dict):
        raise ValueError("comparator.json must contain an object")
    theorems = _names(config.get("theorem_names", []), "comparator theorem_names")
    definitions = _names(config.get("definition_names", []), "comparator definition_names")
    if not (required := theorems | definitions):
        raise ValueError("comparator.json does not name any declarations")
    permitted = _names(config.get("permitted_axioms"), "comparator permitted_axioms")
    targets = _audit_targets(source)
    if missing := required - targets:
        raise ValueError(f"Audit.lean omits comparator declarations: {', '.join(sorted(missing))}")

    reports = _audit_reports(output)
    if missing := targets - reports.keys():
        raise ValueError(f"Missing axiom reports: {', '.join(sorted(missing))}")
    if unexpected := reports.keys() - targets:
        raise ValueError(f"Unexpected axiom reports: {', '.join(sorted(unexpected))}")
    for name, found in reports.items():
        if disallowed := found - permitted:
            raise ValueError(f"{name} uses unpermitted axioms: {', '.join(sorted(disallowed))}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--project", type=Path, default=Path(__file__).resolve().parents[1],
        help="Comparator project root (defaults to the directory above scripts/)",
    )
    args = parser.parse_args()
    output = sys.stdin.read()
    print(output, end="")
    try:
        config = json.loads((args.project / "comparator.json").read_text(encoding="utf-8"))
        source = (args.project / "Audit.lean").read_text(encoding="utf-8")
        validate(config, source, output)
    except (OSError, ValueError) as exc:
        print(f"Axiom audit: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
