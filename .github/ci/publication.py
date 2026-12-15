"""Select publication checks and cache their Lake build products."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

from check_consumers import CASES, PUBLIC_GROUPS, expected_modules
from test_catalog import AUDITS, CI_ONLY, GIT_CASES, TOOLS, catalog_rows, inventory, machine_paths
from test_catalog import machine_projects as discover_projects
from library_graph import graph as library_imports, imports as source_imports

ROOT = Path(__file__).resolve().parents[2]
VENDOR = Path("Vendor")
CI = Path(".github/ci")
BENCHMARKS = Path(".github/benchmarks")
TESTS = Path(".github/tests")
EXTERNAL = CI / "external"
AUDIT = Path(".github/audit")
LAKE_FILES = ("lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain")


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def dependencies(project):
    manifest = json.loads((ROOT / project / "lake-manifest.json").read_text())
    packages = manifest["packages"]
    if not isinstance(packages, list):
        raise ValueError(f"{project}: expected a list of dependencies")
    result = set()
    for package in packages:
        kind = package["type"]
        if kind == "path" and package["dir"]:
            dependency = (ROOT / project / package["dir"]).resolve().relative_to(ROOT)
            if package.get("name") == "OpenTuring" and dependency != Path("."):
                raise ValueError(f"{project}: unexpected OpenTuring package path")
            result.add(dependency)
        elif kind != "git" or package.get("name") == "OpenTuring":
            raise ValueError(f"{project}: unsupported dependency entry")
    return result


def prose(path):
    return path.suffix.lower() == ".md" or (
        "paper" in path.parts and path.suffix.lower() in {".tex", ".pdf", ".bib"}
    )


def lean_sources(directory):
    """Read source inputs, never cached or generated files in hidden directories."""
    if not directory.is_dir():
        raise FileNotFoundError(directory)
    def unreadable(error):
        raise error

    for current, children, files in os.walk(directory, onerror=unreadable):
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
    # Full publication also runs Lean scripts from outside formalization/,
    # independently of any lean_lib / lean_exe declared in the Lake project.
    scripts = ROOT / project.parent / "scripts"
    if project.name == "formalization" and scripts.exists():
        directories.add(scripts.resolve())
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
    for machine, deps in project_deps.items():
        project = projects[machine]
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
    # Git install and host-provider sentinels exercise more than imports.
    # A missing, unparseable or unresolved consumer cannot justify a skip.
    cases = set(GIT_CASES)
    try:
        for group, entries in CASES.items():
            for name, fixture in entries:
                modules = expected_modules(core_edges, ROOT / TESTS / fixture, group == "minimal")
                if group == "host" or not modules or modules & changed:
                    cases.add(name)
    except (OSError, ValueError, TypeError):
        cases = {name for entries in CASES.values() for name, _ in entries}
    return machines, cases


def machine_projects():
    return discover_projects(machine_paths(ROOT))


def route(paths):
    projects = machine_projects()
    project_deps = {}
    standalone = set()
    uncertain = set()
    for name, project in projects.items():
        try:
            deps = dependencies(project)
        except (OSError, ValueError, KeyError, TypeError):
            uncertain.add(name)
        else:
            if Path(".") in deps:
                project_deps[name] = deps
            else:
                standalone.add(name)
    # Unknown inputs exercise every OpenTuring consumer, but not known standalone machines.
    broad = paths is None
    core = core_broad = ownership = contracts = consumers = external = False
    changed_components = set()
    fixtures = set()
    machines = uncertain.copy() if paths is None or any(not prose(path) for path in paths) else set()
    for path in paths or ():
        top = path.parts[0]
        if prose(path):
            continue
        if top in standalone:
            # A local provider can still affect a real consumer; see its manifest below.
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
            if (ROOT / path).is_file():
                fixtures.add(path)
            else:
                core = core_broad = True  # Deleted sources have no reliable head closure.
        elif path.is_relative_to(AUDIT / "tests/OwnershipFixtures") or path in {
            AUDIT / "NamespaceOwnership.lean", AUDIT / "tests/check-namespace-ownership.sh"
        }:
            ownership = True
        elif path == CI / "tests/test_forbidden_imports.py":
            from check_forbidden_imports import GUARDED
            fixtures.update(map(Path, GUARDED))
        elif (path.is_relative_to(CI / "tests") and path.suffix == ".py") or path == AUDIT / "tests/test_contract_reports.py":
            continue  # Python suites always run in the package job.
        elif path.is_relative_to(AUDIT):
            contracts = True
        elif path in {CI / "check_consumers.py", CI / "consumer_workspace.py"}:
            consumers = True
            external |= path == CI / "consumer_workspace.py"
        elif path == CI / "check_external.py" or path.is_relative_to(CI / "external"):
            external = True
        else:
            broad = True
    core |= broad
    core_broad |= broad
    affected_cases = set()
    changed_packages = {path for machine in machines
                        for path in (Path(machine), projects[machine])}
    if changed_components and not core_broad:
        try:
            source_machines, affected_cases = affected_consumers(
                changed_components, projects, project_deps)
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
             if core_broad or consumers or name in affected_cases or TESTS / fixture in fixtures]
    if core:
        fixtures = {p.relative_to(ROOT) for directory in (TESTS, BENCHMARKS)
                    for p in (ROOT / directory).rglob("*.lean")}
    return {
        "public": core or ownership or contracts or bool(fixtures),
        "ownership": core or ownership,
        "contracts": core or contracts,
        "consumers": cases,
        "external": core or external,
        "fixtures": sorted(map(str, fixtures)),
        "machines": [{"name": m, "project": str(projects[m])} for m in sorted(machines)],
    }


def consumer_shards(cases):
    """Balance isolated builds by source closure size, not by fixture count."""
    if not cases:
        return []
    try:
        edges = library_imports(ROOT)
    except (OSError, ValueError):
        edges = None
    fixtures = {key: (group, TESTS / fixture) for group in PUBLIC_GROUPS
                for key, fixture in CASES[group]}
    costs = {}
    for case in cases:
        group, fixture = fixtures[case]
        # Include the consumer itself so a trivial fixture still has a cost.
        try:
            costs[case] = 1 + len(expected_modules(edges, ROOT / fixture, group == "minimal")) if edges is not None else 800
        except (OSError, ValueError):
            # Cost estimation is not validation. Never lose a selected case:
            # package validation and the real consumer still have to pass.
            costs[case] = 800
    # Limit runner startup overhead for narrow edits with a small total closure.
    count = min(len(cases), 20, (sum(costs.values()) + 799) // 800)
    shards = [[] for _ in range(count)]
    loads = [0] * count
    for case in sorted(cases, key=lambda name: (-costs[name], name)):
        index = min(range(count), key=loads.__getitem__)
        shards[index].append(case)
        loads[index] += costs[case]
    return [{"id": i, "cases": batch,
             "git_cases": [name for name in batch if name in GIT_CASES]}
            for i, batch in enumerate(shards, 1)]


def literal(source, name, *, optional=False):
    """A past registry is untrusted data. Never import it, run it or check it out."""
    values = [node.value for node in ast.parse(source).body if isinstance(node, ast.Assign)
              and any(isinstance(target, ast.Name) and target.id == name for target in node.targets)]
    if optional and not values:
        return {}  # This registry was introduced after the original catalog.
    if len(values) != 1:
        raise ValueError(f"Expected a single literal {name}")
    return ast.literal_eval(values[0])


def legacy_git_cases(source):
    """Before the catalog, Git selectors were literal membership filters in the shard plan."""
    filters = [expr.comparators[0] for fn in ast.parse(source).body
               if isinstance(fn, ast.FunctionDef) and fn.name == "consumer_shards"
               for expr in ast.walk(fn) if isinstance(expr, ast.Compare)
               and len(expr.ops) == 1 and isinstance(expr.ops[0], ast.In)
               and isinstance(expr.left, ast.Name) and expr.left.id == "name"]
    if len(filters) != 1:
        raise ValueError("Unknown historical Git selection")
    return ast.literal_eval(filters[0])


def historical_ids(base):
    """Use tracked paths and literal registry data, including both sides of renames."""
    files = {Path(os.fsdecode(path)) for path in
             git("ls-tree", "-r", "-z", "--name-only", base).split(b"\0") if path}

    def sources(directory):
        return {path.relative_to(directory).as_posix(): [] for path in files
                if path.is_relative_to(directory) and path.suffix == ".lean"}

    projects = discover_projects(files, historical=True)
    cases = literal(git("show", f"{base}:{CI}/check_consumers.py"), "CASES")
    catalog = CI / "test_catalog.py"
    previous = git("show", f"{base}:{catalog}") if catalog in files else None
    git_cases = (literal(previous, "GIT_CASES") if previous is not None else
                 legacy_git_cases(git("show", f"{base}:{CI}/publication.py")))
    if not isinstance(git_cases, (list, tuple)) or not all(isinstance(key, str) for key in git_cases):
        raise ValueError("Nonliteral Git case list")
    rows = catalog_rows(sources(TESTS), sources(BENCHMARKS), cases, projects, git_cases=git_cases)
    # Keep the comparison in the publication domain. Local --run measurements
    # are not the CI benchmark elaborations, and must never stand in for them.
    ids = {row["id"] for row in rows if row["mode"] not in {"measure", "tool", "audit", "ci", "external"}}
    for mode, key, legacy in (("tool", "TOOLS", TOOLS), ("audit", "AUDITS", AUDITS),
                              ("ci", "CI_ONLY", CI_ONLY), ("external", "EXTERNAL", {})):
        registry = literal(previous, key, optional=key == "EXTERNAL") if previous is not None else legacy
        ids.update(f"{mode}:{name}" for name, path in registry.items() if Path(path) in files)
    # Pre-catalog checkouts have no registry of parameterized local recipes.
    if previous is not None:
        for name, recipes in literal(previous, "MEASUREMENTS").items():
            if BENCHMARKS / name in files:
                ids.update("measure:" + ":".join((name, *args)) for args in recipes)
    return ids | external_member_ids(files)


def external_member_ids(paths):
    # These are retirement-report members, not individually runnable suites.
    return {f"external-member:{path.name}" for path in paths
            if path.parent == EXTERNAL and path.suffix == ".lean"}


def report_inventory(base):
    """Compare actual stable IDs, not predictions about which jobs might run."""
    try:
        if not base:
            raise ValueError("no comparison base")
        before = historical_ids(base)
        current = {row["id"] for row in inventory(ROOT)}
        current |= external_member_ids(path.relative_to(ROOT) for path in (ROOT / EXTERNAL).glob("*.lean"))
    except (OSError, ValueError, SyntaxError, TypeError, AttributeError, RecursionError,
            subprocess.CalledProcessError):
        message = "Test inventory comparison unavailable. Added and retired IDs unknown; running full OpenTuring matrix."
        known, warning = False, True
    else:
        added, retired = sorted(current - before), sorted(before - current)
        message = f"Test IDs: {len(current)} current, {len(added)} added, {len(retired)} retired."
        if retired:
            message += " Review retired IDs: " + json.dumps(retired)
        if added:
            message += " Added IDs: " + json.dumps(added)
        known, warning = True, bool(retired)
    print("::warning::" + message.replace("%", "%25") if warning else message, file=sys.stderr)
    if path := os.getenv("GITHUB_STEP_SUMMARY"):
        try:
            with open(path, "a") as handle:
                print("    " + message, file=handle)
        except OSError:
            print("::warning::Could not append test inventory to summary; see log.", file=sys.stderr)
    return known


def plan(base):
    paths = None
    if re.fullmatch(r"[0-9a-f]{40}", base) and base != "0" * 40:
        exists = subprocess.run(["git", "cat-file", "-e", base + "^{commit}"], cwd=ROOT)
        if exists.returncode == 0 or subprocess.run(
            ["git", "fetch", "--no-tags", "--depth=1", "origin", base], cwd=ROOT
        ).returncode == 0:
            # PR checkout is the test merge. Include both sides of renames and deletions.
            try:
                changed = git("diff", "--no-renames", "--name-only", "-z", base, "HEAD")
                paths = {Path(os.fsdecode(p)) for p in changed.split(b"\0") if p}
            except subprocess.CalledProcessError:
                paths = None  # A shallow or incomplete base cannot justify skipping a job.
    if not report_inventory(base if paths is not None else None):
        paths = None
    jobs = route(paths)
    jobs["consumer_shards"] = consumer_shards(jobs["consumers"])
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
