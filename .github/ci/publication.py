"""Select publication checks and cache their Lake build products."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tomllib

from check_consumers import CASES, PUBLIC_GROUPS
from library_graph import graph as library_imports, imports as source_imports

ROOT = Path(__file__).resolve().parents[2]
VENDOR = Path("Vendor")
CI = Path(".github/ci")
BENCHMARKS = Path(".github/benchmarks")
TESTS = Path(".github/tests")
AUDIT = Path(".github/audit")
LAKE_FILES = ("lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain")


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def dependencies(project):
    manifest = json.loads((ROOT / project / "lake-manifest.json").read_text())
    return {(ROOT / project / p["dir"]).resolve().relative_to(ROOT)
            for p in manifest["packages"] if p["type"] == "path"}


def prose(path):
    return path.suffix.lower() == ".md" or (
        "paper" in path.parts and path.suffix.lower() in {".tex", ".pdf", ".bib"}
    )


def lean_sources(directory):
    """Read source inputs, never cached or generated files in hidden directories."""
    if not directory.is_dir():
        raise FileNotFoundError(directory)
    for current, children, files in os.walk(directory):
        children[:] = [name for name in children if not name.startswith(".")]
        for name in files:
            if name.endswith(".lean") and name != "lakefile.lean":
                yield Path(current) / name


def project_imports(project):
    """Include all declared source directories, even sources outside the Lake root.

    A dynamic Lake configuration cannot be inferred without executing it. Its
    caller takes the broad fallback instead of guessing its module search path.
    """
    config = ROOT / project / "lakefile.toml"
    if (ROOT / project / "lakefile.lean").exists() or not config.is_file():
        raise ValueError(f"non-static Lake source layout: {project}")
    layout = tomllib.loads(config.read_text())
    directories = {ROOT / project}
    package_source = layout.get("srcDir", ".")
    for component in [*layout.get("lean_lib", []), *layout.get("lean_exe", [])]:
        directories.add((ROOT / project / component.get("srcDir", package_source)).resolve())
    files = set()
    for directory in directories:
        directory.resolve().relative_to(ROOT.resolve())
        files.update(lean_sources(directory))
    return {module for path in files for module in source_imports(path.read_text())}


def dependent_modules(edges, changed):
    """Reverse reachability includes indirect clients and tolerates import cycles."""
    reverse = {}
    for module, imports in edges.items():
        for imported in imports:
            reverse.setdefault(imported, set()).add(module)
    affected, pending = set(), list(changed)
    while pending:
        module = pending.pop()
        if module not in affected:
            affected.add(module)
            pending.extend(reverse.get(module, ()))
    return affected


def affected_consumers(paths, projects, project_deps):
    """Narrow source-only changes using the actual library import graph.

    Deleted or unrecognized modules deliberately fail this analysis. Selecting
    every consumer of that dependency tier covers old import edges without
    depending on stale artifacts or reconstructing an incomplete historical tree.
    """
    core_edges = library_imports(ROOT)
    changed = {".".join(path.with_suffix("").parts) for path in paths}
    if not changed or not changed <= core_edges.keys():
        raise ValueError("changed component is absent from the current source graph")
    affected = dependent_modules(core_edges, changed)
    machines = set()
    for machine, project in projects.items():
        deps = project_deps[machine]
        if not deps & {Path("."), VENDOR}:
            continue
        try:
            # Manifests include transitive local packages. Shared providers are
            # already represented by their graph; inspect each remaining source
            # package independently to avoid collisions such as `Solution`.
            roots = (deps | {project}) - {Path("."), VENDOR}
            imports = set().union(*(project_imports(root) for root in roots))
            if imports & affected:
                machines.add(machine)
        except (OSError, ValueError, TypeError):
            machines.add(machine)
    return machines


def machine_projects():
    projects = {}
    for pattern in ("*/comparator.json", "*/formalization/comparator.json"):
        for config in sorted(ROOT.glob(pattern)):
            project = config.parent.relative_to(ROOT)
            name = project.parts[0]
            if name in projects:
                raise ValueError(f"Multiple comparison projects for {name}")
            projects[name] = project
    scripts = {p.parent.parent.name for p in ROOT.glob("*/scripts/check.sh")}
    if scripts != projects.keys():
        raise ValueError(f"Missing scripts/check.sh: {sorted(projects.keys() - scripts)}; "
                         f"missing comparator.json: {sorted(scripts - projects.keys())}")
    return projects


def route(paths):
    projects = machine_projects()
    project_deps = {name: dependencies(project) for name, project in projects.items()}
    # Missing bases, manual dispatch and unknown inputs exercise every project.
    broad = paths is None
    core = core_broad = ownership = contracts = consumers = False
    changed_components = set()
    fixtures = set()
    machines = set()
    for path in paths or ():
        top = path.parts[0]
        if prose(path):
            continue
        if top in projects:
            machines.add(top)
        elif top == "OpenTuring":
            core = True
            if path.suffix == ".lean" and path.name != "lakefile.lean":
                changed_components.add(path)
            else:
                core_broad = True
        elif top in {"Vendor", *LAKE_FILES}:
            core = core_broad = True
        elif path.suffix == ".lean" and (path.is_relative_to(TESTS) or path.is_relative_to(BENCHMARKS)):
            # The package job checks for dangling consumer references after deletions.
            if (ROOT / path).is_file():
                fixtures.add(path)
        elif path.is_relative_to(AUDIT / "tests/OwnershipFixtures") or path in {
            AUDIT / "NamespaceOwnership.lean", AUDIT / "tests/check-namespace-ownership.sh"
        }:
            ownership = True
        elif (path.is_relative_to(CI / "tests") and path.suffix == ".py") or path == AUDIT / "tests/test_contract_reports.py":
            continue  # Python suites always run in the package job.
        elif path.is_relative_to(AUDIT):
            contracts = True
        elif path == CI / "check_consumers.py":
            consumers = True
        else:
            broad = True
    core |= broad
    core_broad |= broad
    if core:
        fixtures = {p.relative_to(ROOT) for directory in (TESTS, BENCHMARKS)
                    for p in (ROOT / directory).rglob("*.lean")}
    changed_packages = {path for machine in machines
                        for path in (Path(machine), projects[machine])}
    if changed_components and not core_broad:
        try:
            source_machines = affected_consumers(changed_components, projects, project_deps)
            machines.update(source_machines)
        except (OSError, ValueError, TypeError):
            core_broad = True
    if core_broad:
        changed_packages.update({Path("."), VENDOR})
    # Manifests supply transitive path requirements. Apply the same reverse
    # package routing to each tier, including any local machine package.
    for machine, deps in project_deps.items():
        local_change = any(not prose(path) and any(
            dependency.parts and dependency.parts[0] in projects and path.is_relative_to(dependency)
            for dependency in deps)
            for path in paths or ())
        if broad or deps & changed_packages or local_change:
            machines.add(machine)
    cases = [name for group in PUBLIC_GROUPS for name, fixture in CASES[group]
             if core or consumers or TESTS / fixture in fixtures]
    return {
        "public": core or ownership or contracts or bool(fixtures),
        "ownership": core or ownership,
        "contracts": core or contracts,
        "consumers": cases,
        "fixtures": sorted(map(str, fixtures)),
        "machines": [{"name": m, "project": str(projects[m])} for m in sorted(machines)],
    }


def plan(base):
    paths = None
    if re.fullmatch(r"[0-9a-f]{40}", base) and base != "0" * 40:
        exists = subprocess.run(["git", "cat-file", "-e", base + "^{commit}"], cwd=ROOT)
        if exists.returncode == 0 or subprocess.run(
            ["git", "fetch", "--no-tags", "--depth=1", "origin", base], cwd=ROOT
        ).returncode == 0:
            # PR checkout is the test merge. Include both sides of renames and deletions.
            paths = {Path(os.fsdecode(p)) for p in git("diff", "--no-renames", "--name-only",
                                                       "-z", base, "HEAD").split(b"\0") if p}
    jobs = route(paths)
    for key, value in jobs.items():
        print(f"{key}={json.dumps(value, separators=(',', ':'))}")


def layers(project):
    deps = dependencies(project) | {project}
    groups = {}
    if deps & {Path("."), VENDOR}:
        groups["core"] = ([Path("OpenTuring"), VENDOR / "Foundation", *map(Path, LAKE_FILES),
                           *(VENDOR / name for name in LAKE_FILES)], [Path("."), VENDOR])
    if project != Path("."):
        machine = Path(project.parts[0])
        local = sorted(deps - {Path("."), VENDOR})
        inputs = [machine, *(dep for dep in local if not dep.is_relative_to(machine))]
        groups["machine"] = (inputs, local)
    return groups


def cache_keys(project, role="build"):
    # Only a completed build of the layer's own project can publish its cache.
    owner = "core" if project == Path(".") else "machine"
    if role == "consumer":
        return  # External consumers build their own isolated source copies.

    # Later layers import earlier ones. Include their keys even when the consumer source is unchanged.
    compatibility = hashlib.sha256()
    manifest = json.loads((ROOT / project / "lake-manifest.json").read_text())
    pins = sorted((p["name"], p["rev"]) for p in manifest["packages"] if p["type"] == "git")
    compatibility.update((ROOT / project / "lean-toolchain").read_bytes())
    compatibility.update(json.dumps(pins).encode())
    sources = hashlib.sha256()
    for group, (paths, packages) in layers(project).items():
        entries = git("ls-files", "--stage", "-z", "--", *map(str, paths))
        for entry in entries.split(b"\0"):
            if not entry:
                continue
            header, name = entry.split(b"\t", 1)
            p = Path(os.fsdecode(name))
            if prose(p):
                continue
            sources.update(entry + b"\0")
            # Lake rechecks Lean source bodies. A removed module, changed build data,
            # toolchain or manifest starts a fresh archive for this dependency layer.
            compatibility.update(name + b"\0")
            if p.suffix != ".lean" or p.name == "lakefile.lean":
                compatibility.update(header + b"\0")
        label = project.parts[0] if group == "machine" else group
        prefix = f"{label}-{compatibility.hexdigest()[:24]}-"
        if role == "build" and group == owner:
            group = "owned"
        print(f"{group}_prefix={prefix}")
        print(f"{group}_key={prefix}{sources.hexdigest()[:24]}")
        print(f"{group}_paths<<END")
        for package in packages:
            print(package / ".lake/build")
        print("END")


def fetch_mathlib(project):
    groups = layers(project)
    roots = []
    if "core" in groups:
        roots += [Path("OpenTuring"), VENDOR / "Foundation", TESTS, AUDIT, BENCHMARKS]
    if "machine" in groups:
        roots.append(Path(project.parts[0]))
    modules = {module for root in roots for path in lean_sources(ROOT / root)
               for module in source_imports(path.read_text())
               if module == "Mathlib" or module.startswith("Mathlib.")}
    if modules:
        subprocess.run(["lake", "exe", "cache", "get", *sorted(modules)], cwd=ROOT / project, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["plan", "cache-keys", "mathlib"])
    parser.add_argument("argument")
    parser.add_argument("--role", choices=["build", "reader", "consumer"], default="build")
    args = parser.parse_args()
    if args.command == "plan":
        plan(args.argument)
    elif args.command == "cache-keys":
        cache_keys(Path(args.argument), args.role)
    else:
        fetch_mathlib(Path(args.argument))
