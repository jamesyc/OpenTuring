#!/usr/bin/env python3
"""Build a fresh external Lake package against an OpenTuring source export."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

from consumer_workspace import check_compiled_closure, isolated_lake_env, link_pinned_git_cache
from library_graph import closure, graph, imports

ROOT = Path(__file__).resolve().parents[2]
FIXTURES = Path(__file__).resolve().with_name("external")
LAKEFILE = """
name = "FutureConsumer"

[[require]]
name = "OpenTuring"
path = "../library"

[[lean_lib]]
name = "FutureConsumer"
globs = ["FutureConsumer.+"]
"""


def build(work, dependency_cache):
    library = work / "library"
    consumer = work / "consumer"
    expected_fixtures = {path.name: path for path in FIXTURES.glob("*.lean")}
    if not expected_fixtures:
        raise ValueError(f"No external fixture sources under {FIXTURES}")

    env = isolated_lake_env()
    subprocess.run(
        ["bash", str(ROOT / "OpenTuring/export.sh"), "--library", str(library)],
        cwd=work, env=env, check=True,
    )
    if (library / ".git").exists() or (library / ".lake").exists():
        raise RuntimeError("Expected a source-only OpenTuring export")
    shipped_fixtures = {path.name: path for path in
                        (library / FIXTURES.relative_to(ROOT)).glob("*.lean")}
    if shipped_fixtures.keys() != expected_fixtures.keys():
        raise RuntimeError(
            f"Wrong exported fixture inventory: missing {sorted(expected_fixtures.keys() - shipped_fixtures.keys())}, "
            f"unexpected {sorted(shipped_fixtures.keys() - expected_fixtures.keys())}"
        )
    fixtures = {}
    for name, path in sorted(shipped_fixtures.items()):
        if path.is_symlink() or not path.is_file() or not path.resolve().is_relative_to(library.resolve()):
            raise RuntimeError(f"Expected an exported fixture file: {name}")
        source = path.read_bytes()
        if source != expected_fixtures[name].read_bytes():
            raise RuntimeError(f"Exported fixture bytes differ: {name}")
        fixtures[name] = source

    (consumer / "FutureConsumer").mkdir(parents=True)
    shutil.copyfile(library / "lean-toolchain", consumer / "lean-toolchain")
    (consumer / "lakefile.toml").write_text(LAKEFILE)
    for name, source in fixtures.items():
        (consumer / "FutureConsumer" / name).write_bytes(source)
    if dependency_cache is not None:
        link_pinned_git_cache(library, consumer, dependency_cache, env)

    subprocess.run(["lake", "build", "FutureConsumer"], cwd=consumer, env=env, check=True)
    for name in fixtures:
        artifact = (consumer / ".lake/build/lib/lean/FutureConsumer" / name).with_suffix(".olean")
        if not artifact.is_file():
            raise RuntimeError(f"Lake did not build {name}")

    expected = closure(graph(library), {mod for source in fixtures.values() for mod in imports(source.decode("utf-8"))})
    expected = {name for name in expected if name.startswith("OpenTuring.")}
    count = check_compiled_closure(library / ".lake/build/lib/lean", expected, "Exported consumer")
    print(f"Verified {len(fixtures)} external modules and {count} exported OpenTuring imports.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--dependency-cache", type=Path,
        help="optional .lake/packages folder with the pinned third-party Git dependencies",
    )
    args = parser.parse_args()
    if args.dependency_cache is not None and not args.dependency_cache.is_dir():
        parser.error("--dependency-cache must be an existing directory")
    temp_root = Path(tempfile.gettempdir()).resolve()
    if temp_root.is_relative_to(ROOT):
        temp_root = ROOT.parent
    with tempfile.TemporaryDirectory(prefix="openturing-external-", dir=temp_root) as tmp:
        build(Path(tmp), args.dependency_cache)


if __name__ == "__main__":
    main()
