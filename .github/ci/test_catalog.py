"""Data-only test inventory. Usable in exported trees, without Git or publication.py."""
from pathlib import Path, PurePosixPath
import re

from check_consumers import CASES
from library_graph import imports

ROOT = Path(__file__).resolve().parents[2]
GIT_CASES = ("run", "nf", "nf-cs")
# Reproduce the explicitly parameterized measurements, not just elaboration.
MEASUREMENTS = {
    "FormulaSize.lean": (("rows", "128"), ("grouped", "128")),
    "CompactHistory.lean": (("unary", "10"), ("compact", "10"), ("compact", "24")),
}
# One sibling Lake package, not an isolated build per module.
EXTERNAL = {"future-consumer": ".github/ci/check_external.py"}
TOOLS = {
    "library": ".github/ci/check_library.py",
    "foundation": ".github/ci/foundation_provenance.py",
}
AUDITS = {
    "ownership": ".github/audit/NamespaceOwnership.lean",
    "ownership-fixtures": ".github/audit/tests/check-namespace-ownership.sh",
    "contracts": ".github/audit/module_contracts.py",
    "contract-fixtures": ".github/audit/tests/check_module_contracts.py",
}
# These depend on the full checkout, Git fixtures or workflow services. They are
# discoverable, never silently substituted with a weaker local job.
CI_ONLY = {
    "python-ci": "check.sh",
    "python-audit": "check.sh",
    "public-library": ".github/workflows/check.yml",
    "contract-baseline": ".github/audit/contract_baseline.py",
}


def _relative(value):
    text = str(value)
    path = PurePosixPath(text)
    if (not path.parts or path.is_absolute() or ".." in path.parts or str(path) != text
            or any(c in text for c in "\\:\0\n\r")):
        raise ValueError(f"Invalid catalog path: {text!r}")
    return text


def _key(value):
    if not isinstance(value, str) or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]*", value):
        raise ValueError(f"Invalid catalog key: {value!r}")
    return value


def catalog_rows(fixtures, benchmarks, consumers, projects, *, git_cases=None, portable=False):
    """Join relative Lean paths → imports, consumer groups, and machine → project.

    No filesystem access: callers can supply historical input data without
    importing or executing the code of a second revision. IDs are independent
    of enumeration order, shard numbers, and checkout location.
    """
    rows = {}

    def add(mode, name, path, group, modules=(), project="", args=()):
        key = f"{mode}:{name}"
        if key in rows:
            raise ValueError(f"Duplicate case ID: {key}")
        rows[key] = dict(id=key, mode=mode, name=name, path=_relative(path), group=group,
                         imports=sorted(set(modules)), project=project, args=list(args))

    for mode, folder, files in (("fixture", "tests", fixtures),
                                ("benchmark", "benchmarks", benchmarks)):
        for relative, modules in files.items():
            name = _relative(relative)
            if not name.endswith(".lean"):
                raise ValueError(f"Expected Lean source: {name}")
            path = f".github/{folder}/{name}"
            add(mode, name, path, name.split("/")[0] if "/" in name else mode, modules)
            if mode == "benchmark":
                for args in MEASUREMENTS.get(name, ()):
                    add("measure", ":".join((name, *args)), path, mode, modules, args=args)

    git_cases = GIT_CASES if git_cases is None else git_cases
    seen = set()
    for group, entries in consumers.items():
        if group not in {"minimal", "library", "host"}:
            raise ValueError(f"Unknown consumer group: {group}")
        for name, fixture in entries:
            _key(name)
            if name in seen:
                raise ValueError(f"Duplicate consumer name: {name}")
            seen.add(name)
            if fixture not in fixtures:
                raise ValueError(f"{name}: missing fixture {fixture!r}")
            path = f".github/tests/{fixture}"
            add("host" if group == "host" else "clean", name, path, group, fixtures[fixture])
            if not portable and name in git_cases:
                if group != "minimal":
                    raise ValueError(f"{name}: pinned Git cases must be minimal")
                add("git", name, path, group, fixtures[fixture])

    for name, project in projects.items():
        _key(name)
        project = _relative(project)
        if project not in {name, f"{name}/formalization"}:
            raise ValueError(f"Unexpected project for {name}: {project}")
        for mode in ("machine", "source"):
            add(mode, name, f"{name}/scripts/check.sh", "machines", project=project)

    for mode, entries in (("tool", TOOLS), ("audit", AUDITS), ("external", EXTERNAL),
                          ("ci", {} if portable else CI_ONLY)):
        for name, path in entries.items():
            add(mode, name, path, mode)
    return [rows[key] for key in sorted(rows)]


def machine_projects(paths, *, include_core=True, historical=False):
    """Discover machine checks from a live or historical set of relative paths."""
    paths = set(paths)
    projects = {}
    for path in paths:
        if path.name == "comparator.json" and (
                len(path.parts) == 2 or len(path.parts) == 3 and path.parts[1] == "formalization"):
            name = path.parts[0]
            if name in projects:
                raise ValueError(f"Multiple comparison projects for {name}")
            projects[name] = path.parent
    scripts = {path.parts[0] for path in paths
               if len(path.parts) == 3 and path.parts[1:] == ("scripts", "check.sh")}
    # A core-only harness is an explicit alternative to Comparator, not
    # a license to silently drop Comparator from existing machines.
    for path in sorted(paths):
        if len(path.parts) != 3 or path.parts[1:] != ("scripts", "check-partial.sh"):
            continue
        name = path.parts[0]
        if name in projects:
            raise ValueError(f"{name}: both a core-only harness and Comparator are registered")
        if name not in scripts and historical:
            continue  # This harness was not yet scheduled in the base revision.
        project = Path(name) / "formalization"
        if project / "lakefile.toml" not in paths:
            raise ValueError(f"{name}: core check requires a Lake project")
        if include_core:
            projects[name] = project
        else:
            scripts.discard(name)
    if scripts != projects.keys():
        raise ValueError(f"Missing scripts/check.sh: {sorted(projects.keys() - scripts)}; "
                         f"missing comparator.json: {sorted(scripts - projects.keys())}")
    return projects


def machine_paths(root):
    patterns = ("*/comparator.json", "*/formalization/comparator.json",
                "*/scripts/check.sh", "*/scripts/check-partial.sh", "*/formalization/lakefile.toml")
    return {p.relative_to(root) for pattern in patterns for p in root.glob(pattern)}


def inventory(root=ROOT):
    """Discover all present source examples and machine packages, including exports."""
    root = Path(root)

    def examples(directory):
        folder = root / ".github" / directory
        return {file.relative_to(folder).as_posix(): imports(file.read_text(encoding="utf-8"))
                for file in folder.rglob("*.lean")}

    projects = machine_projects(machine_paths(root))
    return catalog_rows(examples("tests"), examples("benchmarks"), CASES, projects,
                        portable=not (root / ".github/ci/publication.py").is_file())
