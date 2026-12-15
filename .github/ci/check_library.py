"""Check every component's source imports and layer contract; no curated facade."""
import argparse
from collections import deque
from fnmatch import fnmatchcase
import json
import os
import re
from pathlib import Path
from urllib.parse import unquote, urlsplit

from library_graph import (build_times, component_report, closure, forbidden_packages, import_entries,
                           imports, modules, negative_imports)

ROOT = Path(__file__).resolve().parents[2]
MACHINE_NAME = re.compile(
    r"Palomar|(?:ZF|PA|I[03]|NF(?:[-_]?CS|U)?|Berkeley|(?<![a-z0-9])B)[-_]?[0-9]{3,}",
    re.IGNORECASE,
)
LINK = re.compile(r"\[[^\]]*\]\(([^\s)]+)(?:\s+\"[^\"]*\")?\)")


def check_document_links(root):
    root = Path(root)
    documents = sorted((root / "OpenTuring").rglob("*.md"))
    documents += [root / name for name in ("Vendor/README.md", ".github/benchmarks/README.md",
                                           ".github/ci/external/README.md")
                  if (root / name).is_file()]
    missing = []
    for document in documents:
        for target in LINK.findall(document.read_text()):
            url = urlsplit(target)
            if url.scheme or url.netloc or not url.path:
                continue
            if not (document.parent / unquote(url.path)).exists():
                missing.append(f"{document.relative_to(root)}: {target}")
    if missing:
        raise ValueError("Missing local documentation targets:\n" + "\n".join(missing))
    return len(documents)


def matches(name, patterns):
    return any(fnmatchcase(name, pattern) for pattern in patterns)


def path_to(edges, start, finish):
    queue, seen = deque([(start, [start])]), set()
    while queue:
        node, path = queue.popleft()
        if node == finish:
            return " -> ".join(path)
        if node not in seen:
            seen.add(node)
            queue.extend((dep, path + [dep]) for dep in sorted(edges.get(node, ())))
    return f"{start} -> {finish}"


def caller_manifest(root, path):
    """Find the containing Lake package, including a machine's external scripts."""
    def package_manifest(directory):
        manifest = directory / "lake-manifest.json"
        if manifest.is_file() or any((directory / config).is_file()
                                     for config in ("lakefile.toml", "lakefile.lean")):
            return manifest
        return None

    for directory in path.parents:
        if directory == root:
            break
        if manifest := package_manifest(directory):
            return manifest
        if directory.parent == root and (manifest := package_manifest(directory / "formalization")):
            return manifest
    return None


def manifest_requirements(manifest):
    packages = json.loads(manifest.read_text())["packages"]
    if not isinstance(packages, list) or any(
        not isinstance(item, dict) or not isinstance(item.get("name"), str) for item in packages
    ):
        raise ValueError("expected a package list with names")
    return {item["name"] for item in packages}


def negative_import_errors(root, path, text, available):
    """Lean accepts nonexistent negative targets. Require real local sources."""
    errors = []
    for dep in negative_imports(text):
        package = dep.partition(".")[0]
        if package in {"OpenTuring", "Turing"}:
            exists = dep in available
        else:
            # A fixture may exclude a machine not shipped in a library-only
            # export. Check it when present, never against cached .oleans.
            if package in {"Challenge", "Solution", "Audit"}:
                manifest = caller_manifest(root, path)
                if manifest is None:
                    continue
                project = manifest.parent
            else:
                project = root / package.replace("_", "-") / "formalization"
                if not project.is_dir():
                    continue
            exists = (project / (dep.replace(".", "/") + ".lean")).is_file()
        if not exists:
            errors.append(f"{path.relative_to(root)}: missing assert_not_imported target {dep}")
    return errors


def caller_import_errors(root, edges):
    """Reject stale component imports even if an old .olean still exists.

    This also works in source exports without Git metadata. The library's own
    imports are already checked through its graph; here we inspect consumers,
    fixtures and machine projects against the same maintained sources.
    """
    errors = []
    requirements = {}
    for directory, children, names in os.walk(root):
        children[:] = [name for name in children
                       if name not in {".git", ".lake", "__pycache__"}
                       and Path(directory) / name != root / "OpenTuring"]
        for name in names:
            if not name.endswith(".lean"):
                continue
            path = Path(directory) / name
            text = path.read_text()
            errors.extend(negative_import_errors(root, path, text, edges))
            fixture = path.is_relative_to(root / ".github/tests")
            if not fixture and "Turing" not in text:
                continue
            imported = imports(text)
            if fixture and "assert_not_imported" in text:
                for dep in forbidden_packages(text, closure(edges, imported)):
                    errors.append(f"{path.relative_to(root)}: forbidden package dependency {dep}")
            relative = path.relative_to(root)
            for dep in imported:
                if dep == "Turing" or dep.startswith("Turing."):
                    errors.append(f"{relative}: removed project import {dep}; use OpenTuring")
            dependencies = [dep for dep in imported
                            if dep == "OpenTuring" or dep.startswith("OpenTuring.")]
            if not dependencies:
                continue
            manifest = caller_manifest(root, path)
            if manifest is not None:
                if manifest not in requirements:
                    try:
                        requirements[manifest] = manifest_requirements(manifest)
                    except (OSError, ValueError, KeyError, TypeError):
                        requirements[manifest] = None
                declared = requirements[manifest]
                if declared is None:
                    errors.append(f"{relative}: missing or malformed Lake manifest {manifest.relative_to(root)}")
                elif "OpenTuring" not in declared:
                    errors.append(f"{relative}: OpenTuring is absent from {manifest.relative_to(root)}")
            for dep in dependencies:
                if dep not in edges:
                    errors.append(f"{relative}: missing component {dep}")
    return errors


def check(root):
    check_document_links(root)
    paths = modules(root)
    if not paths:
        raise SystemExit(f"No maintained OpenTuring component sources under {root / 'OpenTuring'}")
    entries = {name: import_entries(path.read_text()) for name, path in paths.items()}
    edges = {name: {dep for dep, _ in imported} for name, imported in entries.items()}
    policy = json.loads(Path(__file__).with_name("import_layers.json").read_text())
    errors = []
    for source in sorted((root / "OpenTuring").rglob("*")):
        relative = source.relative_to(root)
        if MACHINE_NAME.search(str(relative)):
            errors.append(f"Machine-specific library path: {relative}")
        if source.suffix in {".lean", ".sh"} and source.is_file():
            text = source.read_text()
            if source.suffix == ".lean":
                errors.extend(negative_import_errors(root, source, text, paths))
            for number, line in enumerate(text.splitlines(), start=1):
                if match := MACHINE_NAME.search(line):
                    errors.append(f"{relative}:{number}: machine-specific name {match.group()}")
    for name, deps in sorted(edges.items()):
        if any(private for _, private in entries[name]):
            errors.append(f"{name}: cross-module private imports are not a component contract")
        for dep in sorted(deps):
            if dep == "OpenTuring" or dep.startswith("OpenTuring."):
                if dep not in paths:
                    errors.append(f"{name}: missing component {dep}")
            elif dep.split(".")[0] not in policy["external_roots"]:
                errors.append(f"{name}: unsupported core dependency {dep}")
        for rule in policy["rules"]:
            if not matches(name, rule["from"]) or matches(name, rule.get("except", [])):
                continue
            candidates = closure(edges, deps) if rule["transitive"] else deps
            allowed = set(rule.get("allow_edges", {}).get(name, ()))
            for dep in sorted(candidates - allowed):
                if matches(dep, rule["forbid"]):
                    errors.append(f"{rule['name']}: {path_to(edges, name, dep)}")
    active, complete = set(), set()

    def visit(name, path):
        if name in active:
            errors.append("Cyclic import: " + " -> ".join(path + [name]))
            return
        if name in complete or name not in edges:
            return
        active.add(name)
        for dep in sorted(edges[name]):
            visit(dep, path + [name])
        active.remove(name)
        complete.add(name)

    for name in sorted(edges):
        visit(name, [])
    errors.extend(caller_import_errors(root, edges))
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"Checked import contracts for all {len(paths)} components.")
    print("Verified caller imports of OpenTuring against maintained sources and containing Lake manifests.")
    print("Verified project-local assert_not_imported targets against source modules.")
    print("External dependencies checked by root allowlist; Lean builds resolve their modules.")
    return edges


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--component", action="append", help="report an import closure (repeatable)")
    parser.add_argument("--build-log", type=Path, help="include observed module timings from Lake")
    args = parser.parse_args()
    edges = check(args.root)
    if args.component or args.build_log:
        times = {}
        if args.build_log:
            with args.build_log.open() as log:
                times = build_times(log)
        roots = args.component or [
            "OpenTuring.Machine.Packed.BinaryTable", "OpenTuring.Logic.PackedHaltingFormula",
            "OpenTuring.Arithmetic.Model.BinaryHistory.Syntax", "OpenTuring.Arithmetic.Model.BinaryHistory",
            "OpenTuring.SetTheory.Classes.MembershipClosed", "OpenTuring.ClassicalProof.Named.Tautology",
            "OpenTuring.Compiler.Program", "OpenTuring.RegisterMachine.Tape.UnarySimulation"]
        report = component_report(edges, times, roots)
        print(report)
        if summary := os.environ.get("GITHUB_STEP_SUMMARY"):
            with open(summary, "a") as out:
                print(report, file=out)
