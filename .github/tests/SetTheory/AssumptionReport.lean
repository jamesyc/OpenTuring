module
import Lean
import Turing.SetTheory.Classes.MembershipClosed
import Turing.Arithmetic.Model.BinaryHistory.Complexity
import Turing.Theory.ZF.Independence.NumericalBounds
import Turing.SetTheory.Membership.ZFRank
import Turing.SetTheory.Order.Cardinal
import Turing.SetTheory.Recursion.BoundedSelection
import Turing.SetTheory.Order.WellOrderableCardinal
import Turing.SetTheory.Recursion.DefinableSelection
import Turing.Theory.I0.ProperUltrapower
import Turing.Theory.I3.Model
import Turing.Theory.I3.FiniteSyntax
import Turing.Theory.I3.ChoiceSetup
import Turing.Logic.SecondIncompleteness
import Turing.Logic.ArithmeticCalibration
import Turing.Logic.Membership.ArithmeticSoundness

open Turing.Logic.Membership

/-! Keep the Lean axiom report in Turing/Assumptions.md reproducible. -/
open Lean in
run_cmd do
  let kernel := [`propext, `Quot.sound]
  let classical := `Classical.choice :: kernel
  let groups : List (List Name × List Name) := [
    ([], [`Turing.Logic.DerivabilityData.no_proof_of_internal_consistency,
      `Turing.SetTheory.Classes.TransitiveClass.subset_iff,
      `Turing.SetTheory.Classes.TransitiveClass.transitive_iff,
      `Turing.Theory.I3.hasI3_iff_witness,
      `Turing.Logic.Membership.ArithmeticReading.Represents.extension]),
    ([`Classical.choice], [`Turing.SetTheory.Membership.Pairing.mem_pair, `Turing.SetTheory.Membership.Unions.mem_union]),
    (kernel, [`Turing.Logic.FirstOrder.ZFModel.pureSchemas,
      `Turing.Arithmetic.Model.BinaryHistory.haltingHistoryAt_isSigmaOne,
      `Turing.Arithmetic.Model.BinaryHistory.sigma1Halts_isSigmaOne,
      `Turing.Arithmetic.Model.BinaryHistory.haltsWithin_isSigmaOne]),
    (classical, [`Turing.Arithmetic.Model.BinaryHistory.haltsWithin_iff,
      `Turing.SetTheory.Arithmetic.eval_finBinaryHalting_pad,
      `Turing.Theory.ZF.numerical_bound_of_unprovable_nonhalting]),
    (classical, [`Turing.SquareRepresentation.SquareContext.rank_exists,
      `Turing.SquareRepresentation.SquareContext.cardinal_exists_of_wellOrder,
      `Turing.SquareRepresentation.SquareContext.ClassUpdate.class_recursion_of_wellOrdering,
      `Turing.SetTheory.Membership.allPowers_exists, `Turing.SetTheory.Membership.hierarchy_agreement,
      `Turing.Logic.FirstOrder.ZFModel.rank_exists, `Turing.Logic.FirstOrder.ZFModel.rank_unique, `Turing.SetTheory.Order.initialOrdinal_of_wellOrder,
      `Turing.SetTheory.Recursion.recursion_of_definable_selector, `Turing.Theory.I0.models_properUltrapower_iff,
      `Turing.Theory.I3.Membership.models_withI3_iff, `Turing.Logic.ArithmeticCalibration.neg_unprovable,
      `Turing.Theory.I3.Witness.preserves_finite_formula, `Turing.Theory.I3.choiceSetup_of_countable_model])]
  for (expected, declarations) in groups do
    for decl in declarations do
      unless (← getEnv).contains decl do throwError "Missing audited declaration {decl}"
      let actual ← collectAxioms decl
      unless actual.toList.all expected.contains && expected.all actual.contains do
        throwError "Update assumption report for {decl}: expected {expected}, got {actual}"
