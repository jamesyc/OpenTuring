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

from consumer_workspace import check_compiled_closure, isolated_lake_env, link_pinned_git_cache
from library_graph import closure, graph, imports

ROOT = Path(__file__).resolve().parents[2]
PUBLIC_GROUPS = ("minimal", "library", "host")
CASES = {
    "minimal": [("run", "Machine/PartialRun.lean"), ("membership", "Logic/Membership.lean"),
                ("compact-numeral", "Logic/CompactNumeral.lean"),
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
             ("postfix", "Encoding/Postfix.lean"),
             ("detachment", "Calculus/Detachment.lean"),
             ("binary-implication", "Calculus/BinaryImplication.lean"),
             ("source-proof-commands", "Search/ProofCommands.lean"),
             ("command-plans", "Search/CommandPlans.lean"),
             ("command-plan-framing", "Search/CommandPlanFraming.lean"),
             ("register-support", "RegisterMachine/Support.lean"),
             ("partial-decoder", "RegisterMachine/PartialDecoder.lean"),
             ("packed-decoder", "RegisterMachine/PackedDecoder.lean"),
             ("native-macros", "RegisterMachine/NativeMacros.lean"),
             ("native-walk", "RegisterMachine/NativeWalk.lean"),
             ("finite-forward", "Machine/ForwardSimulation.lean"),
             ("cantor-stack", "Encoding/CantorStack.lean"),
             ("cantor-stack-registers", "RegisterMachine/CantorStack.lean"),
             ("chunk-lookup", "Encoding/ChunkLookup.lean"),
             ("graph-accessibility", "Machine/GraphAccessibility.lean"),
             ("nf", "Theory/NF.lean"),
             ("nf-singletons", "Theory/NFSingletons.lean"),
             ("cantorian", "SetTheory/Cantorian.lean"),
             ("nf-cs", "Theory/NFCS.lean"),
             ("nf-quine-atom", "Theory/NFQuineAtom.lean"),
             ("nf-applicative-cs", "Theory/NFApplicativeCS.lean"),
             ("nfu-inhabited", "Theory/NFUInhabited.lean"),
             ("nfu-stratified", "Theory/NFUStratified.lean"),
             ("nf-finite-cardinal", "Theory/NFFiniteCardinal.lean"),
             ("nf-chart", "Theory/NFChart.lean"),
             ("nf-cardinals", "Theory/NFCardinals.lean"),
             ("nf-infinity", "Theory/NFInfinity.lean"),
             ("nf-arithmetic", "Theory/NFArithmetic.lean"),
             ("nfu-relation-graph", "Theory/NFURelationGraph.lean"),
             ("nfu-infinity", "Theory/NFUInfinity.lean"),
             ("nfu-cantorian-graphs", "Theory/NFUCantorianGraphs.lean"),
             ("nfu-fixed-zf", "Theory/NFUFixedZF.lean"),
             ("nfu-classes", "Theory/NFUClasses.lean"),
             ("recurrent-patterns", "SetTheory/RecurrentPatterns.lean"),
             ("class-partition", "SetTheory/ClassPartition.lean"),
             ("class-preparation", "SetTheory/ClassPreparation.lean"),
             ("nfu-partition", "Theory/NFUPartition.lean"),
             ("nfu-recurrent-patterns", "Theory/NFURecurrentPatterns.lean"),
             ("nfu-raw-relation-codes", "Theory/NFURawRelationCodes.lean"),
             ("nfu-fixed-infinity", "Theory/NFUFixedInfinity.lean"),
             ("expanded-names", "Logic/ExpandedNames.lean"),
             ("class-model-universes", "SetTheory/ClassModelUniverses.lean"),
             ("register-placement", "RegisterMachine/StorePlacement.lean"),
             ("axiom-program", "Calculus/CGB2AxiomProgram.lean"),
             ("cgb2-interpreter", "Calculus/CGB2Interpreter.lean"),
             ("cgb2-finite-execution", "Calculus/CGB2FiniteExecution.lean")],
    "library": [("machine", "Machine/NewMachine.lean"), ("language", "Arithmetic/ArithmeticLanguage.lean"),
                ("compact-history", "Logic/CompactHistory.lean"),
                ("zipper-replay", "Machine/ZipperReplay.lean"),
                ("native-handoff", "RegisterMachine/NativeHandoff.lean"),
                ("model-tree-loops", "RegisterMachine/ModelTreeLoops.lean"),
                ("square-tags", "Encoding/SquareTags.lean"),
                ("ordinary-syntax-api", "Arithmetic/OrdinarySyntaxAPI.lean"),
                ("neutral-cardinal", "SetTheory/NeutralCardinal.lean"),
                ("nf-pa", "Theory/NFPA.lean"),
                ("nf-arithmetic-reading", "Theory/NFArithmeticReading.lean"),
                ("nf-arithmetic-interpretation", "Theory/NFArithmeticInterpretation.lean"),
                ("nfcs-arithmetic-companion", "Theory/NFCSArithmeticCompanion.lean"),
                ("internal-proof", "FirstOrder/InternalProof.lean"),
                ("internal-finite-elimination", "FirstOrder/InternalFiniteElimination.lean"),
                ("internal-herbrand", "FirstOrder/InternalHerbrand.lean"),
                ("internal-term-evaluation", "FirstOrder/InternalTermEvaluation.lean"),
                ("nf-finite-core-completeness", "Theory/NFFiniteCoreCompleteness.lean"),
                ("nf-finite-proofs", "Theory/NFFiniteProofs.lean"),
                ("nf-finite-presentation", "Theory/NFFinitePresentation.lean"),
                ("nf-finite-herbrand", "Theory/NFFiniteHerbrand.lean"),
                ("nf-finite-local", "Theory/NFFiniteLocal.lean"),
                ("nf-finite-numerical", "Theory/NFFiniteNumerical.lean"),
                ("nf-finite-satisfaction", "Theory/NFFiniteSatisfaction.lean"),
                ("nf-finite-satisfaction-transport", "Theory/NFFiniteSatisfactionTransport.lean"),
                ("nf-internal-evaluation", "Theory/NFInternalEvaluation.lean"),
                ("nf-cantorian-evaluation", "Theory/NFCantorianEvaluation.lean"),
                ("nf-supported-local-clauses", "Theory/NFSupportedLocalClauses.lean"),
                ("nf-supported-window-satisfaction", "Theory/NFSupportedWindowSatisfaction.lean"),
                ("nf-prepared-rigidity", "Theory/NFPreparedRigidity.lean"),
                ("nf-prepared-geometry", "Theory/NFPreparedGeometry.lean"),
                ("nfu-finite-evaluation-preparation", "Theory/NFUFiniteEvaluationPreparation.lean"),
                ("nfu-source-finite-bank", "Theory/NFUSourceFiniteBank.lean"),
                ("internal-propositional", "FirstOrder/InternalPropositional.lean"),
                ("internal-formula-interpretation", "FirstOrder/InternalFormulaInterpretation.lean"),
                ("internal-boolean-evaluation", "FirstOrder/InternalBooleanEvaluation.lean"),
                ("internal-splitting", "Calculus/InternalSplitting.lean"),
                ("applicative-first-order", "Calculus/ApplicativeFirstOrder.lean"),
                ("applicative-finite-core", "Calculus/ApplicativeFiniteCore.lean"),
                ("applicative-finite-readback", "Calculus/ApplicativeFiniteReadback.lean"),
                ("nf-bounded-reading", "Theory/NFBoundedReading.lean"),
                ("row-algebra", "Calculus/RowAlgebra.lean"),
                ("numerical-operations", "Calculus/NumericalOperations.lean"),
                ("applicative-nfu", "Integration/ApplicativeNFU.lean"),
                ("applicative-nfu-cs", "Integration/ApplicativeNFUCS.lean"),
                ("applicative-nfu-coding", "Integration/ApplicativeNFUCoding.lean"),
                ("applicative-core-transfer", "Integration/ApplicativeCoreTransfer.lean"),
                ("applicative-transfer", "Integration/ApplicativeTransfer.lean"),
                ("supported-derivatives", "SetTheory/SupportedDerivatives.lean"),
                ("graph-conjugation", "SetTheory/GraphConjugation.lean"),
                ("supported-singleton-lowering", "SetTheory/SupportedSingletonLowering.lean"),
                ("supported-singleton-actions", "SetTheory/SupportedSingletonActions.lean"),
                ("supported-preobjects", "SetTheory/SupportedPreobjects.lean"),
                ("supported-tower", "SetTheory/SupportedTower.lean"),
                ("supported-typed-tower", "SetTheory/SupportedTypedTower.lean"),
                ("supported-typed-operations", "SetTheory/SupportedTypedOperations.lean"),
                ("supported-typed-relations", "SetTheory/SupportedTypedRelations.lean"),
                ("supported-canonical-graphs", "SetTheory/SupportedCanonicalGraphs.lean"),
                ("supported-rigidity", "SetTheory/SupportedRigidity.lean"),
                ("preparation-finite-avoidance", "SetTheory/PreparationFiniteAvoidance.lean"),
                ("finite-inverse-chains", "SetTheory/FiniteInverseChains.lean"),
                ("positioned-evaluation", "SetTheory/PositionedEvaluation.lean"),
                ("positioned-evaluation-transport", "SetTheory/PositionedEvaluationTransport.lean"),
                ("internal-local-evaluation", "SetTheory/InternalLocalEvaluation.lean"),
                ("canonical-index-tables", "SetTheory/CanonicalIndexTables.lean"),
                ("inner-class-colorings", "SetTheory/InnerClassColorings.lean"),
                ("nfu-partition-printer", "Integration/NFUPartitionPrinterAssumptions.lean"),
                ("nfu-numeral-calculation", "Integration/NFUNumeralCalculationAssumptions.lean"),
                ("nfu-finite-clause", "Integration/NFUFiniteClauseAssumptions.lean"),
                ("nfu-height-bridge", "Integration/NFUHeightBridgeAssumptions.lean"),
                ("nfu-bank-printer", "Integration/NFUBankPrinterAssumptions.lean"),
                ("nfu-finite-bank-transfer", "Integration/NFUFiniteBankTransfer.lean"),
                ("refutation-forcing", "Logic/RefutationForcing.lean"),
                ("finite-collection", "Arithmetic/FiniteCollection.lean"),
                ("history-syntax", "Arithmetic/HistorySyntax.lean"),
                ("bounded-history", "Arithmetic/BoundedHistory.lean"),
                ("binary-bounds", "SetTheory/BinaryBounds.lean"),
                ("arithmetic-blocks", "RegisterMachine/ArithmeticBlocks.lean"),
                ("model-macros", "RegisterMachine/ModelMacros.lean"),
                ("model-iteration", "Arithmetic/ModelIteration.lean"),
                ("model-cantor-epochs", "Arithmetic/ModelCantorEpochs.lean"),
                ("model-foundation", "Arithmetic/ModelFoundation.lean"),
                ("totalized-direct", "Arithmetic/TotalizedDirect.lean"),
                ("model-command-plans", "Search/ModelCommandPlans.lean"),
                ("model-detachment", "Calculus/ModelDetachment.lean"),
                ("model-simulation", "RegisterMachine/ModelSimulation.lean"),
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
                ("terminal-packed", "Machine/TerminalPacked.lean"),
                ("terminal-forward", "Machine/TerminalForward.lean"),
                ("coercion", "Logic/CoercionBehavior.lean"),
                ("cgb2-model-operations", "Calculus/CGB2ModelOperations.lean"),
                ("named-definability", "Arithmetic/NamedDefinability.lean"),
                ("tree-algebra-data", "Arithmetic/TreeAlgebraData.lean"),
                ("binary-universes", "SetTheory/BinaryUniverses.lean"),
                ("relative-constructible-model", "SetTheory/RelativeConstructibleModel.lean"),
                ("constructible-order", "SetTheory/ConstructibleOrder.lean"),
                ("constructible-preparation", "SetTheory/ConstructiblePreparation.lean"),
                ("coded-isomorphism", "SetTheory/CodedIsomorphism.lean"),
                ("nfu-preparation", "Theory/NFUPreparation.lean"),
                ("nfu-proof-theory", "Theory/NFUProofTheory.lean"),
                ("nfu-proof-extensions", "Theory/NFUProofExtensions.lean"),
                ("internal-cardinals", "SetTheory/InternalCardinals.lean"),
                ("supported-pool", "SetTheory/SupportedPool.lean"),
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
    core_modules = {m for m in reachable if m.partition(".")[0] == "OpenTuring"}
    if missing := core_modules - edges.keys():
        raise ValueError(f"{source}: missing OpenTuring sources: {sorted(missing)}")
    if minimal:
        # Test support must never introduce a provider or library import.
        if "OTAxiomCheck" in reachable:
            if imports((ROOT / ".github/ci/OTAxiomCheck.lean").read_text()) != ["Lean"]:
                raise ValueError("OTAxiomCheck must import only Lean")
            reachable = reachable - {"OTAxiomCheck"}
        unexpected = {m for m in reachable if m not in edges and
                      m.split(".")[0] not in {"Init", "Std", "Lean"}}
        if unexpected:
            raise ValueError(f"{source}: unexpected minimal dependencies: {sorted(unexpected)}")
    return core_modules


def check_artifacts(consumer, source, group, name, env, edges=None, git_ref=None):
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
    if git_ref:
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=library, env=env, text=True).strip()
        if head != git_ref:
            raise RuntimeError(f"{group}/{name}: expected Git revision {git_ref}, got {head}")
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
    count = check_compiled_closure(build, core_modules, f"{group}/{name}")
    print(f"Verified {group}/{name}: {count} compiled OpenTuring components.", flush=True)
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


def check_group(work, cases, dependency_cache, git_ref, git_url, *, warm=False):
    library = work / "library"
    env = isolated_lake_env()
    edges = None
    if not git_ref:
        subprocess.run(["bash", str(ROOT / "OpenTuring/export.sh"), "--library", str(library)], env=env, check=True)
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
        if dependency_cache is not None:
            link_pinned_git_cache(ROOT if git_ref else library, consumer, dependency_cache, env)
        build = library / ".lake/build"
        if not git_ref and (build.exists() or build.is_symlink()):
            # Dependencies may retain builds; compiled OpenTuring files may not.
            shutil.rmtree(build)
        measure_build(consumer, env, f"{kind}/{name} clean OpenTuring")
        edges = check_artifacts(consumer, source, kind, name, env, edges, git_ref)
        if warm:
            measure_build(consumer, env, f"{kind}/{name} warm")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dependency-cache", type=Path)
    parser.add_argument("--warm", action="store_true", help="also benchmark a second build after verification")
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
        check_group(Path(tmp), cases, args.dependency_cache, args.git_ref, args.git_url, warm=args.warm)
