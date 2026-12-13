#!/usr/bin/env python3
"""Check the B279 statement snapshot and its OpenTuring declaration baseline.

The baseline was renewed for the project rename. It pins the maintained source
spelling without depending on an earlier checkout or an old project namespace.
Lean's PublishedStatementEquivalence proves the mathematical relationships to
the live statement; these fingerprints detect subsequent source changes.
"""

import argparse
import hashlib
import importlib.util
from pathlib import Path

MACHINE = Path(__file__).resolve().parents[1]
ROOT = MACHINE.parent
PROJECT = MACHINE / "formalization"
STATEMENT = PROJECT / "Berkeley_279" / "PublishedStatement.lean"

SHARED = {
    "OpenTuring/Logic/Membership": "Formula lift rename shift substMap subst Bound pushValue eval Context ContextSub Row shiftContext ND sourceIff allPrefix Closed Neg",
    "OpenTuring/Logic/Membership/Equality": "fixedRefl fixedSym fixedTrans fixedEqElem",
    "OpenTuring/Logic/Membership/UncheckedSetFormula": "UncheckedSetFormula falsity eq mem both either implies neg iff every someSet eachIn someIn allOf anyOf empty subset successor numeral unorderedPair orderedPair graphValue functionOn functionInto inductiveSet omegaSet transitive ordinal hierarchy rank",
    "OpenTuring/SetTheory/Classes/CodedSatisfaction": "syntaxRow validRow syntaxCode agreesAway atomicTruth rowTruth truthSet mappedAssignment internallyElementaryOn",
    "OpenTuring/SetTheory/Arithmetic/Internal": "Empty Succ Pair OrderedPair At FunctionOn Inductive Omega NatObject Numeral Add Mul BitCons",
    "OpenTuring/Logic/History": "Configuration",
    "OpenTuring/Arithmetic/SigmaSyntax": "ArithTerm SigmaFormula ArithTerm.bound SigmaFormula.bound ArithTerm.value SigmaFormula.value ArithTerm.natValue SigmaFormula.natEval",
    "OpenTuring/SetTheory/Arithmetic/SigmaEvaluation": "ArithTerm.graph SigmaFormula.internalEval",
    "OpenTuring/Machine/Packed/Format": "Row RowFormat Table standard width capacity radix Table.lookup decode",
    "OpenTuring/Machine/Packed": "Configuration blank Machine StandardMachine Machine.ofLiteral Machine.rowCode Machine.row? step",
    "OpenTuring/Machine/Binary": "Action Transition",
    "OpenTuring/Machine/Binary/StateEncoding": "StateEncoding",
    "OpenTuring/Machine/Packed/SymbolicTable": "rowTargetCodes stateCodes StateLabel start_mem_stateCodes row_target_mem_stateCodes stateEncoding startLabel symbolicTable",
    "OpenTuring/Logic/SetGraphs": "natObject",
    "OpenTuring/Logic/Arithmetic": "addition multiplication bitCons",
    "OpenTuring/Logic/TapeFormulas": "Levels someConfig leftMove move",
    "OpenTuring/Logic/BinaryHistoryFormula": "successfulRow binaryStep atConfiguration binaryHistory",
    "OpenTuring/Logic/BinaryHaltingFormula": "blankStart missingRows missingRow missingRowFormula binaryHalting",
    "OpenTuring/Logic/PackedHaltingFormula": "packedHalting packedBlankHalting",
    "Berkeley_279/Machine/Literal": "packedLiteral",
}

# OpenTuring rename baseline: statement bytes and ordered shared projections.
# Refresh only after reviewing the changed declarations and their Lean proofs.
PUBLISHED_SHA256 = "a6df1b6d6fb6b1617d73a01150b4c4ca337d64912df2179c0d3a46e49b300d04"
SHARED_SHA256 = "46ee33e8a3ce64c87c20f0738f39493973bf93c6257fa80b4e26a9098c06edef"

spec = importlib.util.spec_from_file_location(
    "b279_current_projection", MACHINE / "scripts" / "generate_challenge.py"
)
projection = importlib.util.module_from_spec(spec)
spec.loader.exec_module(projection)


def sha256(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def shared_fingerprint() -> str:
    hashes = []
    for module, names in SHARED.items():
        source = ROOT if module.startswith("OpenTuring/") else PROJECT
        current = projection.project_section(source, module, names)
        hashes.append(sha256(current))
    return sha256("".join(hashes))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", required=True)
    parser.parse_args()

    if shared_fingerprint() != SHARED_SHA256:
        raise SystemExit("Shared declaration projections differ from the OpenTuring baseline")
    if sha256(STATEMENT.read_text()) != PUBLISHED_SHA256:
        raise SystemExit("PublishedStatement.lean differs from the OpenTuring baseline")
    print(f"Statement snapshot and {len(SHARED)} shared declaration groups checked.")


if __name__ == "__main__":
    main()
