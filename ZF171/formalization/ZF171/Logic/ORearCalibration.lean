module

public import OpenTuring.Logic.Membership.SecondIncompleteness
public import ZF171.Logic.Status
public import ZF171.Logic.FoundationOmega
public import OpenTuring.Theory.ZF.FoundationModels
public import ZF171.Logic.ORearLanguage

open OpenTuring.Logic.Membership

/-! Inside ordinary first-order ZF, an O'Rear refutation implies an internal
halting history for the concrete machine. This implication also supplies
sufficient conditions for independence in terms of ordinary proof predicates. -/

@[expose] public section
namespace ZF171.Logic

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Theory.ZF

/-- A ZF derivation of the implication from arithmetized O'Rear refutation
on its own natural numbers to the literal machine's set-coded halting history. -/
theorem provable_orear_refutation_implies_H171 : Provable (.imp orearRefutation H171) := by
  apply provable_of_valid_in_zf
  intro V _ _ _ s h
  apply (haltFormula_eval _ s).mpr
  have M : Model (fun x y : V => x ∈ y) := OpenTuring.SetTheory.Representation.NDSemantics.all_source_zf_axioms_valid V
  exact internalHalts_of_orear (FoundationOmega.presentation V)
    (FoundationOmega.peano V M) M s h

/-- Ordinary ZF with an O'Rear refutation adjoined suffices as a
consistency witness for two-sided independence of the ZF171 halting sentence. -/
theorem independence_of_consistentWith_orear (h : OpenTuring.Logic.Membership.Theory.Consistent (OpenTuring.Logic.AxiomSet.adjoin Axiom orearRefutation)) :
    IndependenceGoal := by
  apply independenceGoal_iff_consistentWith.mpr
  apply (Theory.consistent_adjoin_iff_not_derives_neg (T := Axiom) (p := H171)).mpr
  intro hneg
  exact (Theory.consistent_adjoin_iff_not_derives_neg (T := Axiom) (p := orearRefutation)).mp h
    ((Theory.deduction Axiom).compose provable_orear_refutation_implies_H171 hneg)

/-- An ordinary provability predicate satisfying the derivability conditions
gives a second-incompleteness reduction whenever ordinary ZF proves its
refutations translate into the O'Rear predicate. -/
theorem independence_of_internal_refutation_translation (D : OpenTuring.Logic.DerivabilityData (Theory.deduction Axiom))
    (compile : Provable (.imp (D.box .bot) orearRefutation)) : IndependenceGoal := by
  apply independenceGoal_iff_consistentWith.mpr
  apply (Theory.consistent_adjoin_iff_not_derives_neg (T := Axiom) (p := H171)).mpr
  exact D.no_negative_of_refutation_implications standard_consistency compile
    provable_orear_refutation_implies_H171

end ZF171.Logic
