module
import Lean
import OpenTuring.SetTheory.Classes.MembershipClosed
import OpenTuring.Arithmetic.Model.BinaryHistory.Complexity
import OpenTuring.Theory.ZF.Independence.NumericalBounds
import OpenTuring.SetTheory.Membership.ZFRank
import OpenTuring.SetTheory.Order.Cardinal
import OpenTuring.SetTheory.Recursion.BoundedSelection
import OpenTuring.SetTheory.Order.WellOrderableCardinal
import OpenTuring.SetTheory.Recursion.DefinableSelection
import OpenTuring.Theory.I0.ProperUltrapower
import OpenTuring.Theory.I3.Model
import OpenTuring.Theory.I3.FiniteSyntax
import OpenTuring.Theory.I3.ChoiceSetup
import OpenTuring.Logic.SecondIncompleteness
import OpenTuring.Logic.ArithmeticCalibration
import OpenTuring.Logic.Membership.ArithmeticSoundness

open OpenTuring.Logic.Membership

/-! Keep the Lean axiom report in OpenTuring/Assumptions.md reproducible. -/
open Lean in
run_cmd do
  let kernel := [`propext, `Quot.sound]
  let classical := `Classical.choice :: kernel
  let groups : List (List Name × List Name) := [
    ([], [`OpenTuring.Logic.DerivabilityData.no_proof_of_internal_consistency,
      `OpenTuring.SetTheory.Classes.TransitiveClass.subset_iff,
      `OpenTuring.SetTheory.Classes.TransitiveClass.transitive_iff,
      `OpenTuring.Theory.I3.hasI3_iff_witness,
      `OpenTuring.Logic.Membership.ArithmeticReading.Represents.extension]),
    ([`Classical.choice], [`OpenTuring.SetTheory.Membership.Pairing.mem_pair, `OpenTuring.SetTheory.Membership.Unions.mem_union]),
    (kernel, [`OpenTuring.Logic.FirstOrder.ZFModel.pureSchemas,
      `OpenTuring.Arithmetic.Model.BinaryHistory.haltingHistoryAt_isSigmaOne,
      `OpenTuring.Arithmetic.Model.BinaryHistory.sigma1Halts_isSigmaOne,
      `OpenTuring.Arithmetic.Model.BinaryHistory.haltsWithin_isSigmaOne]),
    (classical, [`OpenTuring.Arithmetic.Model.BinaryHistory.haltsWithin_iff,
      `OpenTuring.SetTheory.Arithmetic.eval_finBinaryHalting_pad,
      `OpenTuring.Theory.ZF.numerical_bound_of_unprovable_nonhalting]),
    (classical, [`OpenTuring.SquareRepresentation.SquareContext.rank_exists,
      `OpenTuring.SquareRepresentation.SquareContext.cardinal_exists_of_wellOrder,
      `OpenTuring.SquareRepresentation.SquareContext.ClassUpdate.class_recursion_of_wellOrdering,
      `OpenTuring.SetTheory.Membership.allPowers_exists, `OpenTuring.SetTheory.Membership.hierarchy_agreement,
      `OpenTuring.Logic.FirstOrder.ZFModel.rank_exists, `OpenTuring.Logic.FirstOrder.ZFModel.rank_unique, `OpenTuring.SetTheory.Order.initialOrdinal_of_wellOrder,
      `OpenTuring.SetTheory.Recursion.recursion_of_definable_selector, `OpenTuring.Theory.I0.models_properUltrapower_iff,
      `OpenTuring.Theory.I3.Membership.models_withI3_iff, `OpenTuring.Logic.ArithmeticCalibration.neg_unprovable,
      `OpenTuring.Theory.I3.Witness.preserves_finite_formula, `OpenTuring.Theory.I3.choiceSetup_of_countable_model])]
  for (expected, declarations) in groups do
    for decl in declarations do
      unless (← getEnv).contains decl do throwError "Missing audited declaration {decl}"
      let actual ← collectAxioms decl
      unless actual.toList.all expected.contains && expected.all actual.contains do
        throwError "Update assumption report for {decl}: expected {expected}, got {actual}"
