"""Audit all component signatures/axioms and optionally compare an explicit baseline.

The report describes every exported OpenTuring declaration, not a selected facade.
Type hashes use SHA-256 of a canonical table of Lean expression nodes. They are
change detectors, not proof certificates; the Lean kernel checks the source.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

from contract_report import FORMAT, parse_report, validate_report

ROOT = Path(__file__).resolve().parents[2]


def modules(root):
    """Inventory source files independently of the publication import graph."""
    return {".".join(path.relative_to(root).with_suffix("").parts)
            for path in (root / "OpenTuring").rglob("*.lean")}


def audit(names, batch_size, memory_mb, coverage="selected"):
    if not names:
        raise ValueError("No OpenTuring components selected for auditing")
    result = {}
    for start in range(0, len(names), batch_size):
        batch = names[start:start + batch_size]
        checked = subprocess.run(
            ["lean", f"-M{memory_mb}", "--run", ".github/audit/ModuleContracts.lean", *batch],
            cwd=ROOT, text=True, stdout=subprocess.PIPE, check=True)
        received = set()
        for line in checked.stdout.splitlines():
            record = json.loads(line)
            name = record["module"]
            if name not in batch or name in received:
                raise RuntimeError(f"Unexpected or duplicate module report: {name}")
            received.add(name)
            declarations = {}
            for decl in record["declarations"]:
                declaration = decl.pop("name")
                node_table = json.dumps(decl.pop("type"), ensure_ascii=False, separators=(",", ":"))
                decl["type_sha256"] = hashlib.sha256(node_table.encode()).hexdigest()
                body = decl.pop("exposed_definition")
                decl["exposed_definition_sha256"] = None if body is None else hashlib.sha256(
                    json.dumps(body, ensure_ascii=False, separators=(",", ":")).encode()).hexdigest()
                # These dependencies are sets; traversal order is not an interface change.
                decl["axioms"] = sorted(decl["axioms"])
                decl["private_type_dependencies"] = sorted(decl["private_type_dependencies"])
                if declaration in declarations:
                    raise RuntimeError(f"Duplicate declaration report: {declaration}")
                declarations[declaration] = decl
            record.pop("module")
            record["declarations"] = dict(sorted(declarations.items()))
            record["aliases"].sort(key=lambda row: row["name"])
            # The map of simp sets has no order; entries within each set do.
            record["simp_sets"].sort(key=lambda row: row["attribute"])
            result[name] = record
        if received != set(batch):
            raise RuntimeError(f"Missing module reports: {sorted(set(batch) - received)}")
        print(f"Audited {start + len(batch)}/{len(names)} components.", flush=True)
    if coverage == "complete" and not any(module["declarations"] for module in result.values()):
        raise RuntimeError("Complete OpenTuring audit found no public declarations; check namespace coverage")
    return {"format": FORMAT, "coverage": coverage,
            "lean_toolchain": (ROOT / "lean-toolchain").read_text().strip(),
            "modules": dict(sorted(result.items()))}


def compare(previous, current):
    """Describe intentional API edits without requiring beta compatibility shims."""
    try:
        validate_report(previous)
    except ValueError as error:
        return {"status": "invalid_baseline", "reason": str(error)}
    validate_report(current)
    if previous["format"] != FORMAT or current["format"] != FORMAT:
        return {"status": "incomparable_format", "previous_format": previous["format"],
                "current_format": current["format"]}
    old, new = previous["modules"], current["modules"]
    # Absence establishes a removal/addition only when that side audited all
    # components. A selected report says nothing about excluded components.
    compared = old.keys() & new.keys()
    unbaselined = new.keys() - old.keys()
    excluded = old.keys() - new.keys()
    if previous["coverage"] == "complete":
        compared |= unbaselined
        unbaselined = set()
    if current["coverage"] == "complete":
        compared |= excluded
        excluded = set()
    changes = {}
    for module in sorted(compared):
        if module not in old:
            changes[module] = {"status": "added"}
        elif module not in new:
            changes[module] = {"status": "removed"}
        elif old[module] != new[module]:
            before, after = old[module]["declarations"], new[module]["declarations"]
            # Pretty printing depends on the elaboration environment. Format 4
            # baselines may omit readable types entirely.
            changed_declarations = {}
            for name in sorted(before.keys() & after.keys()):
                a, b = before[name], after[name]
                fields = sorted(key for key in (a.keys() | b.keys()) - {"type_text"}
                                if a.get(key) != b.get(key))
                if fields:
                    changed_declarations[name] = fields
            changed_exports = sorted(key for key in (old[module].keys() | new[module].keys()) - {"declarations"}
                                     if old[module].get(key) != new[module].get(key))
            if before.keys() == after.keys() and not changed_declarations and not changed_exports:
                continue
            changes[module] = {
                "status": "changed", "added_declarations": sorted(after.keys() - before.keys()),
                "removed_declarations": sorted(before.keys() - after.keys()),
                "changed_declarations": changed_declarations,
                "readable_changes": {
                    name: {"before": before.get(name, {}).get("type_text"),
                           "after": after.get(name, {}).get("type_text"),
                           "fields": changed_declarations.get(name, [])}
                    for name in sorted((before.keys() ^ after.keys()) | changed_declarations.keys())},
                "changed_exports": changed_exports,
            }
    return {"status": "compared", "toolchain_changed": previous["lean_toolchain"] != current["lean_toolchain"],
            "previous_coverage": previous["coverage"], "current_coverage": current["coverage"],
            "compared_module_count": len(compared),
            "unbaselined_current_modules": sorted(unbaselined),
            "excluded_baseline_modules": sorted(excluded), "modules": changes}


def compare_baseline(path, current):
    """Report unusable optional baselines without interrupting the current audit."""
    try:
        previous = parse_report(path.read_bytes())
    except (OSError, ValueError) as error:
        return {"status": "invalid_baseline", "reason": str(error)}
    return compare(previous, current)


def summary(diff):
    lines = ["## Public component contracts", ""]
    if diff["status"] == "compared":
        changes = diff["modules"]
        lines += [f"{len(changes)} component contracts changed across {diff['compared_module_count']} compared components; toolchain changed: {diff['toolchain_changed']}.", ""]
        if diff["excluded_baseline_modules"]:
            lines += [f"The current module selection excludes {len(diff['excluded_baseline_modules'])} baseline components.", ""]
        if diff["unbaselined_current_modules"]:
            lines += [f"{len(diff['unbaselined_current_modules'])} current components were outside the selected baseline; their prior contracts are unknown.", ""]
        if changes:
            lines += ["| Component | Change |", "| --- | --- |"]
            for module, change in changes.items():
                detail = change["status"]
                if detail == "changed":
                    detail = (f"{len(change['added_declarations'])} declarations added; "
                              f"{len(change['removed_declarations'])} removed; "
                              f"{len(change['changed_declarations'])} changed")
                    if change["changed_exports"]:
                        detail += "; " + ", ".join(change["changed_exports"])
                lines.append(f"| `{module}` | {detail} |")
            for module, change in changes.items():
                for name, declaration in change.get("readable_changes", {}).items():
                    lines += ["", f"### `{name}`", "", f"Owner: `{module}`.", ""]
                    if declaration["fields"]:
                        lines += ["Changed fields: " + ", ".join(declaration["fields"]) + ".", ""]
                    for label, field in (("Before", "before"), ("After", "after")):
                        if declaration[field] is not None:
                            lines += [f"{label}:", "", "```lean", declaration[field], "```", ""]
    else:
        lines += ["No comparable baseline: " + diff["status"].replace("_", " ") + ".", "",
                  "The current report remains available as the baseline for the next comparison."]
    lines += ["", "See `public-contract-diff.json` for declaration names and changed fields.", ""]
    return "\n".join(lines)


def catalog(report):
    """A readable inventory of every audited component, without a facade."""
    lines = ["# OpenTuring component contracts", "", f"Coverage: {report['coverage']}.", "",
             f"Lean toolchain: `{report['lean_toolchain']}`.", "",
             "This audit reads compiled artifacts; the documented prior Lake build establishes source freshness.", "",
             "Types show caller obligations; axiom lists describe Lean's metatheory, not object-theoretic Choice.", ""]
    for name, module in report["modules"].items():
        lines += [f"## `{name}`", ""]
        for declaration, data in module["declarations"].items():
            lines += [f"### `{declaration}`", "", "```lean", data.get("type_text", "-- type unavailable"), "```", "",
                      "Lean axioms: " + (", ".join(f"`{a}`" for a in data["axioms"]) or "none") + ".", ""]
    return "\n".join(lines)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*")
    parser.add_argument("--batch-size", type=int, default=24)
    parser.add_argument("--memory-mb", type=int, default=3072,
                        help="Lean allocator limit for each audit process (default: 3072 MiB)")
    parser.add_argument("--output", type=Path, default=Path(".lake/reports/public-contracts.json"))
    parser.add_argument("--baseline", type=Path, help="compare with a reviewed report, respecting its component coverage")
    parser.add_argument("--baseline-if-available", type=Path,
                        help="compare a CI baseline when present; explicitly report its absence")
    parser.add_argument("--report-only-diff", action="store_true",
                        help="report reviewed API changes without requiring backwards compatibility")
    parser.add_argument("--diff-output", type=Path, default=Path(".lake/reports/public-contract-diff.json"))
    parser.add_argument("--summary", type=Path, default=Path(".lake/reports/public-contract-diff.md"))
    parser.add_argument("--catalog", type=Path, help="also write a Markdown inventory to this path")
    args = parser.parse_args(argv)
    if args.baseline and args.baseline_if_available:
        parser.error("choose one baseline option")
    if args.batch_size <= 0:
        parser.error("--batch-size must be positive")
    if args.memory_mb <= 0:
        parser.error("--memory-mb must be positive")
    available = modules(ROOT)
    if not available or not (ROOT / "lakefile.toml").is_file() or not (ROOT / "Vendor/Foundation").is_dir():
        parser.error("Expected the OpenTuring package and vendored Foundation source roots")
    names = sorted(args.modules or available)
    missing = set(names) - available
    if missing:
        parser.error(f"Unknown components: {sorted(missing)}")
    report = audit(names, args.batch_size, args.memory_mb,
                   coverage="selected" if args.modules else "complete")
    validate_report(report)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    if args.catalog:
        args.catalog.parent.mkdir(parents=True, exist_ok=True)
        args.catalog.write_text(catalog(report))
    baseline = args.baseline or args.baseline_if_available
    if baseline and baseline.is_file():
        diff = compare_baseline(baseline, report)
    elif args.baseline:
        raise SystemExit(f"Missing required baseline: {baseline}")
    else:
        diff = {"status": "baseline_unavailable" if baseline else "baseline_not_requested"}
    args.diff_output.parent.mkdir(parents=True, exist_ok=True)
    args.diff_output.write_text(json.dumps(diff, indent=2, sort_keys=True) + "\n")
    args.summary.parent.mkdir(parents=True, exist_ok=True)
    args.summary.write_text(summary(diff))
    if baseline and not args.report_only_diff and (diff["status"] != "compared" or
            diff["toolchain_changed"] or diff["modules"] or diff["unbaselined_current_modules"]):
        raise SystemExit(f"Component contracts changed or are incomparable; review {args.diff_output}.")
    count = sum(len(module["declarations"]) for module in report["modules"].values())
    print(f"{report['coverage'].capitalize()} audit checked {len(names)} component modules "
          f"and {count} declarations, their export metadata and public axiom dependencies.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
