"""Build independent external consumers and check their exact component closures."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from time import monotonic

from library_graph import closure, graph, imports

ROOT = Path(__file__).resolve().parents[2]
PUBLIC_GROUPS = ("minimal", "library", "host")
CASES = {
    "minimal": [("run", "Machine/PartialRun.lean"), ("membership", "Logic/Membership.lean"),
             ("unary-simulation", "RegisterMachine/UnarySimulation.lean"),
             ("observation-syntax", "Logic/ObservationSyntax.lean"),
             ("grouped-syntax", "Logic/GroupedSyntax.lean"),
             ("binary-table", "Machine/BinaryTable.lean"),
             ("named-tautology", "Logic/NamedTautology.lean"),
             ("scoped-formula", "Logic/ScopedFormula.lean"),
             ("sentence-theory", "Logic/SentenceTheory.lean"),
             ("class-embedding", "SetTheory/ClassGraphEmbedding.lean"),
             ("forcing-language", "SetTheory/ForcingTranslation.lean"),
             ("finite-prefix", "Calculus/FiniteBeforeAX.lean"),
             ("counter-expressions", "Calculus/CounterExpressions.lean"),
             ("expanded-names", "Logic/ExpandedNames.lean"),
             ("class-model-universes", "SetTheory/ClassModelUniverses.lean"),
             ("register-placement", "RegisterMachine/StorePlacement.lean"),
             ("axiom-program", "Calculus/CGB2AxiomProgram.lean"),
             ("cgb2-interpreter", "Calculus/CGB2Interpreter.lean"),
             ("cgb2-finite-execution", "Calculus/CGB2FiniteExecution.lean")],
    "library": [("machine", "Machine/NewMachine.lean"), ("language", "Arithmetic/ArithmeticLanguage.lean"),
                ("history-syntax", "Arithmetic/HistorySyntax.lean"),
                ("bounded-history", "Arithmetic/BoundedHistory.lean"),
                ("binary-bounds", "SetTheory/BinaryBounds.lean"),
                ("arithmetic-blocks", "RegisterMachine/ArithmeticBlocks.lean"),
                ("membership-closed", "SetTheory/MembershipClosed.lean"),
                ("generic-compiler", "Search/GenericCompiler.lean"),
                ("weak-laws", "Arithmetic/ArithmeticLaws.lean"),
                ("weak-transport", "Arithmetic/WeakArithmeticTransport.lean"),
                ("weak-model-assembly", "Arithmetic/WeakModelAssembly.lean"),
                ("guarded-universes", "Arithmetic/GuardedUniverses.lean"),
                ("membership-interpretation", "FirstOrder/MembershipInterpretation.lean"),
                ("bounded-preimage", "SetTheory/BoundedPreimage.lean"),
                ("i0-class-graph", "SetTheory/I0ClassGraph.lean"),
                ("finite-symbols", "Logic/FiniteSymbolData.lean"),
                ("finite-definability", "Logic/FiniteDefinability.lean"),
                ("gate-validity", "Calculus/GenericGateValidity.lean"),
                ("internal-prefix", "Calculus/FiniteBeforeAXInternal.lean"),
                ("presentation", "Arithmetic/EffectivePresentation.lean"),
                ("proof-search", "Logic/ProofCompilerSearch.lean"),
                ("interval-syntax", "Machine/VerifyInterval.lean"),
                ("packed-replay-tactic", "Machine/PackedReplay.lean"),
                ("coercion", "Logic/CoercionBehavior.lean"),
                ("cgb2-model-operations", "Calculus/CGB2ModelOperations.lean"),
                ("named-definability", "Arithmetic/NamedDefinability.lean"),
                ("tree-algebra-data", "Arithmetic/TreeAlgebraData.lean"),
                ("binary-universes", "SetTheory/BinaryUniverses.lean"),
                ("relative-constructible-model", "SetTheory/RelativeConstructibleModel.lean"),
                ("class-operations-universes", "SetTheory/ClassOperationsUniverses.lean"),
                ("calibration-theory", "Theory/CalibrationTheory.lean"),
                ("i3", "Theory/I3Extension.lean"), ("berkeley", "Theory/BerkeleyExtension.lean"),
                ("i0", "Theory/I0Extension.lean")],
    "host": [("host-dependencies", "Integration/HostDependencies.lean")],
}


PACKAGE_PATHS = """
script packagePaths do
  let workspace ← getWorkspace
  let mut paths := #[]
  for name in [`Consumer, `OpenTuring, `Foundation, `mathlib] do
    if let some pkg := workspace.findPackageByName? name then
      paths := paths.push #[name.toString, pkg.dir.toString, pkg.leanLibDir.toString]
  IO.println (Lean.toJson paths).compress
  return 0
"""


def expected_modules(edges, source, minimal):
    reachable = closure(edges, imports(source.read_text()))
    if minimal:
        unexpected = {m for m in reachable if m not in edges and
                      m.split(".")[0] not in {"Init", "Std", "Lean"}}
        if unexpected:
            raise ValueError(f"{source}: unexpected minimal dependencies: {sorted(unexpected)}")
    return {m for m in reachable if m.startswith("OpenTuring.")}


def check_artifacts(consumer, source, group, name, env, edges=None):
    result = subprocess.check_output(
        ["lake", "script", "run", "packagePaths"], cwd=consumer, env=env, text=True)
    packages = {package: (Path(directory), Path(build))
                for package, directory, build in json.loads(result)}
    required = {"Consumer", "OpenTuring"}
    if missing := required - packages.keys():
        raise RuntimeError(f"{group}/{name}: Lake workspace missing packages {sorted(missing)}")
    for package in required:
        directory, build = packages[package]
        if not directory.is_dir() or not build.is_dir():
            raise RuntimeError(f"{group}/{name}: missing source or build root for {package}: "
                               f"{directory}, {build}")
    if not (packages["Consumer"][1] / "Consumer.olean").is_file():
        raise RuntimeError(f"{group}/{name}: missing compiled consumer")
    library, build = packages["OpenTuring"]
    if group == "host":
        if not {"Foundation", "mathlib"} <= packages.keys():
            raise RuntimeError(f"{group}/{name}: missing host-declared providers")
        if packages["Foundation"][0].resolve() != (library / "Vendor").resolve():
            raise RuntimeError(f"{group}/{name}: Foundation was not resolved to the host-selected snapshot")
    if edges is None:
        edges = graph(library)
        if not edges:
            raise RuntimeError(f"{group}/{name}: no OpenTuring source modules under {library}")
    core_modules = expected_modules(edges, source, group == "minimal")
    for module in closure(edges, imports(source.read_text())):
        package = module.split(".")[0]
        if package == "OpenTuring" and (
            module not in edges or package not in packages or
            not packages[package][1].joinpath(*module.split(".")).with_suffix(".olean").is_file()
        ):
            raise RuntimeError(f"{group}/{name}: missing source or compiled module {module}")
    actual = {".".join(p.relative_to(build).with_suffix("").parts)
              for p in (build / "OpenTuring").rglob("*.olean")}
    if not core_modules or not actual:
        raise RuntimeError(f"{group}/{name}: expected a nonempty compiled OpenTuring closure")
    if actual != core_modules:
        raise RuntimeError(f"{group}/{name}: unexpected {sorted(actual - core_modules)}, "
                           f"missing {sorted(core_modules - actual)}")
    print(f"Verified {group}/{name}: {len(actual)} compiled OpenTuring components.", flush=True)
    return edges


def lake_jobs(lines):
    """Separate scheduled work (including cached jobs) from observed builds."""
    scheduled = None
    built = openturing = 0
    for line in lines:
        if match := re.search(r"Build completed successfully \((\d+) jobs?\)", line):
            scheduled = int(match[1])
        if match := re.search(r"\[\d+/\d+\] Built (\S+)", line):
            built += 1
            openturing += match[1].startswith("OpenTuring.")
    return scheduled, built, openturing


def measure_build(consumer, env, label):
    command = ["lake", "build", "Consumer"]
    if sys.platform == "linux" and Path("/usr/bin/time").exists() and os.getenv("GITHUB_ACTIONS"):
        command = ["/usr/bin/time", "-f", f"{label}: %U s user, %S s system, %M KiB peak process RSS", *command]
    start = monotonic()
    with subprocess.Popen(command, cwd=consumer, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True) as process:
        def stream():
            for line in process.stdout:
                print(line, end="")
                yield line
        scheduled, built, openturing = lake_jobs(stream())
        if process.wait():
            raise subprocess.CalledProcessError(process.returncode, command)
    print(f"{label}: {monotonic() - start:.2f}s elapsed, {scheduled or 'unknown'} Lake jobs, "
          f"{built} observed builds ({openturing} OpenTuring)", flush=True)


def check_group(work, cases, dependency_cache, git_ref, git_url):
    library = work / "library"
    edges = None
    if not git_ref:
        subprocess.run(["bash", str(ROOT / "OpenTuring/export.sh"), "--library", str(library)], check=True)
    for kind, name, fixture in cases:
        consumer = work / name
        consumer.mkdir()
        shutil.copyfile(ROOT / "lean-toolchain", consumer / "lean-toolchain")
        if git_ref:
            url = git_url or "https://github.com/jamesyc/OpenTuring.git"
            requirement = f'require OpenTuring from git {json.dumps(url)} @ "{git_ref}"'
        else:
            requirement = 'require OpenTuring from "../library"'
        if kind == "host":
            if git_ref:
                raise ValueError("Host-provider integration uses the local exported snapshot; omit --git-ref")
            manifest = json.loads((ROOT / "lake-manifest.json").read_text())
            mathlib = next(package for package in manifest["packages"] if package["name"] == "mathlib")
            requirement = (f'require Foundation from "../library/Vendor"\n'
                           f'require mathlib from git {json.dumps(mathlib["url"])} @ {json.dumps(mathlib["rev"])}\n'
                           + requirement)
        (consumer / "lakefile.lean").write_text(
            f'module\nimport Lake\nopen Lean Lake DSL\npackage Consumer\n'
            f'{requirement}\nlean_lib Consumer\n{PACKAGE_PATHS}')
        source = ROOT / ".github/tests" / fixture
        shutil.copyfile(source, consumer / "Consumer.lean")
        if dependency_cache:
            packages = consumer / ".lake/packages"
            packages.mkdir(parents=True)
            for dependency in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]:
                cached = dependency_cache / dependency["name"]
                if dependency["type"] == "git" and cached.is_dir():
                    (packages / cached.name).symlink_to(cached.resolve(), target_is_directory=True)
        if not git_ref:
            # Dependencies may retain builds from this exported source, but each
            # case starts without any compiled OpenTuring component.
            shutil.rmtree(library / ".lake/build", ignore_errors=True)
        env = os.environ.copy()
        env.pop("LEAN_PATH", None)
        env.pop("LEAN_SRC_PATH", None)
        env["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
        measure_build(consumer, env, f"{kind}/{name} clean OpenTuring")
        edges = check_artifacts(consumer, source, kind, name, env, edges)
        measure_build(consumer, env, f"{kind}/{name} warm")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dependency-cache", type=Path)
    parser.add_argument("--group", choices=[*PUBLIC_GROUPS, "public"], default="public")
    parser.add_argument("--git-url", help="URL for the tested Git checkout (defaults to the published repository)")
    parser.add_argument("--git-ref", help="test the documented Git requirement at an immutable commit")
    parser.add_argument("--case", action="append", dest="cases",
                        help="run only this named consumer; may be repeated")
    args = parser.parse_args()
    if args.dependency_cache is not None and not args.dependency_cache.is_dir():
        parser.error("--dependency-cache must be an existing directory")
    if args.git_ref and not re.fullmatch(r"[0-9a-f]{40}", args.git_ref):
        parser.error("--git-ref must be a full commit SHA")
    if args.git_url and not args.git_ref:
        parser.error("--git-url requires --git-ref")
    if args.git_ref and (args.group == "host" or "host-dependencies" in (args.cases or ())):
        parser.error("host integration uses a local exported snapshot; omit --git-ref")
    groups = PUBLIC_GROUPS if args.group == "public" else (args.group,)
    if args.git_ref:
        groups = tuple(group for group in groups if group != "host")
    cases = [(kind, name, fixture) for kind in groups for name, fixture in CASES[kind]
             if not args.cases or name in args.cases]
    unknown = set(args.cases or ()) - {name for _, name, _ in cases}
    if unknown:
        parser.error("Unknown consumer for selected groups: " + ", ".join(sorted(unknown)))
    temp_root = Path(tempfile.gettempdir()).resolve()
    if temp_root.is_relative_to(ROOT):
        temp_root = ROOT.parent
    with tempfile.TemporaryDirectory(prefix="openturing-consumers-", dir=temp_root) as tmp:
        check_group(Path(tmp), cases, args.dependency_cache, args.git_ref, args.git_url)
