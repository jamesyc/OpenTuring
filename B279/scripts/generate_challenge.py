#!/usr/bin/env python3
"""Project current statement declarations into a Palomar-allowlisted Challenge."""

import argparse
from pathlib import Path
import re
import sys

MACHINE = Path(__file__).resolve().parents[1]
ROOT = MACHINE.parent
PROJECT = MACHINE / "formalization"

sys.path.insert(0, str(ROOT / "OpenTuring/scripts"))
from frozen_membership_projection import frozen_internal_source

# Selections are in dependency order. Keep the proof-calibration modules out
# of the Challenge, while preserving the exact source spelling of each definition.
LIBRARY = {
    "OpenTuring/Logic/AxiomSet": "AxiomSet extend adjoin",
    "OpenTuring/Logic/Membership": "Formula lift rename shift substMap subst Bound pushValue eval Context ContextSub Row shiftContext ND sourceIff allPrefix Closed Neg Theory Derives Consistent AssignmentValid",
    "OpenTuring/Logic/Membership/Equality": "fixedRefl fixedSym fixedTrans fixedEqElem",
    "OpenTuring/SetTheory/Axioms": "fixedExt fixedEmpty fixedPair fixedUnion fixedPower fixedOmega fixedFoundation separationFormula functionalityFormula replacementFormula sepIndex repAIndex repBIndex repCIndex separationSchema replacementSchema",
    "OpenTuring/Theory/ZF/Axioms": "FixedAxiom Axiom",
    "OpenTuring/Logic/Membership/UncheckedSetFormula": "UncheckedSetFormula falsity eq mem both either implies neg iff every someSet eachIn someIn allOf anyOf empty subset successor numeral unorderedPair orderedPair graphValue functionOn functionInto inductiveSet omegaSet transitive ordinal hierarchy rank",
    "OpenTuring/SetTheory/Classes/CodedSatisfaction": "syntaxRow validRow syntaxCode agreesAway atomicTruth rowTruth truthSet mappedAssignment internallyElementaryOn",
    "OpenTuring/SetTheory/Arithmetic/Internal": "Empty Succ Pair OrderedPair At FunctionOn Inductive Omega NatObject Numeral Add Mul BitCons",
    "OpenTuring/Logic/History": "Configuration",
    "OpenTuring/Arithmetic/SigmaSyntax": "ArithTerm SigmaFormula ArithTerm.bound SigmaFormula.bound ArithTerm.value SigmaFormula.value ArithTerm.natValue SigmaFormula.natEval",
    "OpenTuring/SetTheory/Arithmetic/SigmaEvaluation": "ArithTerm.graph SigmaFormula.internalEval",
    "OpenTuring/Theory/Berkeley/Sentence": "bijection initialOrdinal criticalPoint berkeleyAt berkeleyAxiom",
    "OpenTuring/Theory/Berkeley/Extension": "withBerkeley",
    "OpenTuring/Theory/Berkeley/ZF": "zfBerkeley",
    "OpenTuring/Machine/PartialRun": "advance Halts",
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
}
MACHINE_STATEMENTS = {
    "Berkeley_279/Machine/Literal": "packedLiteral machine",
    "Berkeley_279/Theory/Axiom": "Axiom Provable Consistent Model",
    "Berkeley_279/Theory/Soundness": "RepresentsArithmetic ArithmeticSigma1Sound",
    "Berkeley_279/Statement": "haltingSentence MachineConsistencyGoal IndependenceChallenge",
}
COMMAND = re.compile(
    r"(?m)^(?:/[-]|--|(?:@\[|(?:public |private |protected |noncomputable )*"
    r"(?:def|abbrev|inductive|structure|theorem|lemma|example|instance|export|"
    r"universe|open|namespace|variable|section|end|set_option|attribute)\b))"
)
DECLARATION = re.compile(
    r"^(?:public |private |protected |noncomputable )*"
    r"(?:def|abbrev|inductive|structure|theorem|lemma)\s+(\S+)"
)
SCOPING = re.compile(r"^(?:namespace|section|end|open|export|universe|variable)\b")
# The source modules export proof names that the frozen statement never uses.
WITHOUT_EXPORTS = {
    "Berkeley_279/Statement",
    "Berkeley_279/Theory/Axiom",
}
# These generic state-enumeration declarations are now universe-polymorphic.
# The frozen Challenge instantiates their carrier in universe zero.
FROZEN_STATE_UNIVERSE = {
    "OpenTuring/Machine/Binary/StateEncoding",
    "OpenTuring/Logic/BinaryHistoryFormula",
    "OpenTuring/Logic/BinaryHaltingFormula",
}
# These universe-zero spelling aliases only belong to the frozen numbered
# statement. The live syntax has the polymorphic value operation.
FROZEN_SIGMA_ALIASES = {
    "ArithTerm.natValue": "abbrev ArithTerm.natValue (t : ArithTerm) (s : Nat → Nat) : Nat := t.value s",
    "SigmaFormula.natEval": "abbrev SigmaFormula.natEval (φ : SigmaFormula) (s : Nat → Nat) : Prop := φ.value s",
}
HEADER = """module
public import Std
public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.Data.Fin.Embedding

@[expose] public section

/-! Standalone comparison statement for the current interfaces. Regenerate with
`python3 scripts/generate_challenge.py --write`. Preservation of the original
published predicates is checked in `Berkeley_279.PublishedStatementEquivalence`. -/
"""
TARGETS = """namespace Berkeley_279

open OpenTuring.Machine.Packed

theorem nonhalting_iff_consistency :
    (¬OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step Machine.machine) blank) ↔ Theory.Consistent := by
  sorry

theorem exactClaim : IndependenceChallenge := by
  sorry

end Berkeley_279
"""


def project_section(source: Path, module: str, names: str) -> str:
    """Select named declarations and retain their scoping commands."""
    # Read the current definitions under their frozen section names. Keep
    # the original scoping commands even where the proofs now live separately.
    if module == "OpenTuring/Machine/Binary":
        text = (source / module / "Transition.lean").read_text()
        text = text.replace("direction : Direction", "direction : Turing.Dir")
    elif module == "OpenTuring/SetTheory/Arithmetic/Internal":
        text = frozen_internal_source(source / "OpenTuring")
    else:
        text = (source / f"{module}.lean").read_text()
    if module == "OpenTuring/Logic/BinaryHaltingFormula":
        # The frozen section includes the scope of the history predicates,
        # now defined separately from the sentence interpretation.
        predicates = (source / "OpenTuring/SetTheory/BinaryHistory/Basic.lean").read_text()
        text = text.replace("@[expose] public section", predicates, 1)
    if module in {"OpenTuring/Logic/BinaryHistoryFormula", "OpenTuring/Logic/BinaryHaltingFormula"}:
        syntax = (source / module / "Syntax.lean").read_text()
        anchor = "open OpenTuring.Machine.Binary (Transition" + (" StateEncoding)" if "Halting" in module else ")")
        text = text[:text.rindex(anchor)] + syntax[syntax.index(anchor):]
    if module in {"OpenTuring/Logic/BinaryHaltingFormula", "OpenTuring/Logic/PackedHaltingFormula"}:
        text = text.split("\nnamespace OpenTuring.Logic.Membership\n", 1)[0]
    if module == "OpenTuring/Machine/Packed/Format":
        # Table extensionality lies outside the frozen row definitions.
        text = text.split("\nnamespace Table\n", 1)[0] + "\nend OpenTuring.Machine.Packed\n"
    # Restore the bundled embedding used by the frozen statement.
    if module == "OpenTuring/Machine/Binary/StateEncoding":
        text = text.replace("code : Q → Nat\n  injective : ∀ ⦃a b⦄, code a = code b → a = b", "code : Q ↪ Nat")
    elif module == "OpenTuring/Machine/Packed/SymbolicTable":
        text = text.replace("Subtype.val, fun _ _ h => Subtype.ext h", "⟨Subtype.val, Subtype.val_injective⟩")
    elif module in {"OpenTuring/Logic/BinaryHistoryFormula", "OpenTuring/Logic/BinaryHaltingFormula"}:
        text = text.replace("(code : Q → Nat)", "(code : Q ↪ Nat)")
    positions = [match.start() for match in COMMAND.finditer(text)] + [len(text)]
    selected = []
    remaining = set(names.split())
    aliases = []
    history_template = None
    if module == "OpenTuring/Arithmetic/SigmaSyntax":
        aliases = [declaration for name, declaration in FROZEN_SIGMA_ALIASES.items() if name in remaining]
        remaining.difference_update(FROZEN_SIGMA_ALIASES)
    for start, end in zip(positions, positions[1:]):
        block = text[start:end].rstrip()
        declaration = DECLARATION.match(block)
        if declaration is not None and declaration[1] == "binaryHistoryWith":
            history_template = block.replace(
                "binaryHistoryWith (edge : Levels → Levels → UncheckedSetFormula)\n    ",
                "binaryHistory ",
            )
        if declaration is not None and declaration[1] in remaining:
            if module == "OpenTuring/Machine/Packed/Format" and declaration[1] in {"capacity", "radix"}:
                # Std's Nat power instance is the one used by the source module.
                nat_pow = "@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))"
                block = block.replace("2 ^ ", f"{nat_pow} 2 ")
            if module == "Berkeley_279/Theory/Soundness" and declaration[1] == "ArithmeticSigma1Sound":
                block = block.replace("∀ env : Nat → Nat, phi.value env", "∀ env, phi.natEval env")
            if declaration[1] == "binaryHistory":
                # Both statement checks use the same verified flat specialization.
                call = "binaryHistoryWith (binaryStep states code table) initial terminal"
                if not history_template or block != history_template.split(":=", 1)[0] + ":=\n  " + call:
                    raise ValueError("binaryHistory no longer specializes the flat transition template")
                block = history_template.replace("edge s t", "binaryStep states code table s t")
            selected.append(block)
            remaining.remove(declaration[1])
        elif SCOPING.match(block):
            # The published statement predates the arithmetic syntax namespace.
            if block.startswith(("namespace ", "end ")):
                block = block.replace("OpenTuring.Arithmetic.Syntax", "OpenTuring.Logic.FirstOrder")
            elif block.startswith("open "):
                block = block.removesuffix(" OpenTuring.Arithmetic.Syntax")
            if block.startswith("open ") and block.endswith(" in"):
                continue
            if block.startswith("export"):
                if module in WITHOUT_EXPORTS:
                    continue
                block = block.replace(" checkBound_sound", "").replace(" checkBound", "")
            if block == "end OpenTuring.Logic.FirstOrder":
                selected.extend(aliases)
            selected.append(block)
    if remaining:
        raise ValueError(f"{module}: missing {', '.join(sorted(remaining))}")
    section = "\n".join(selected)
    if module in FROZEN_STATE_UNIVERSE:
        section = section.replace("Q : Type v", "Q : Type")
    return f"-- {module}.lean\nsection\n{section}\nend\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()

    sections = [
        project_section(source, module, declarations)
        for source, entries in [(ROOT, LIBRARY), (PROJECT, MACHINE_STATEMENTS)]
        for module, declarations in entries.items()
    ]
    expected = "\n".join([HEADER, *sections, TARGETS])
    if len(expected.splitlines()) > 1000 or len(expected.encode()) > 100 * 1024:
        raise SystemExit("The standalone statement exceeds the pinned Palomar size limits")
    path = PROJECT / "Challenge.lean"
    if args.write:
        path.write_text(expected)
    elif path.read_text() != expected:
        raise SystemExit(f"{path} differs from the frozen statement projection")


if __name__ == "__main__":
    main()
