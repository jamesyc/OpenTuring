module

public import NFCS149.ModelRows
public import NFCS149.ModelProofs
public import OpenTuring.Arithmetic.Model.CantorStack

/-! The internal generator preserves genuine proofs and administrative headers.
Its rank may be nonstandard, and its stack retains an arbitrary exterior.
-/

@[expose] public section
namespace NFCS149.ModelRows

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.Model.Iteration OpenTuring.Arithmetic.Model.CantorStack
open NFCS149.ModelPostfix NFCS149.ModelProofs

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem output_zero (parameter cache top stack : A) :
    output hPA parameter (zeroA A) cache top stack =
      pack (six (zeroA A) parameter cache) (pairC A top stack) := by
  apply (output_iff hPA ..).mpr
  refine ⟨top, stack, ?_, ?_⟩
  · simpa only [(basicLaws_of_model hPA).add_zero] using
      Iteration.zero (f := next parameter) hPA (stateCode (zeroA A) cache top stack)
  · rw [(basicLaws_of_model hPA).add_zero]

theorem output_successor (parameter rank cache top stack : A) :
    output hPA parameter (succA A rank) cache top stack =
      output hPA parameter rank (succA A cache)
        (value .cantorian (succA A rank) parameter cache)
        (pack (six (succA A rank) parameter cache) (pairC A top stack)) := by
  apply (output_iff hPA ..).mpr
  obtain ⟨lastTop, lastStack, ran, atOutput⟩ := output_spec hPA parameter rank (succA A cache)
    (value .cantorian (succA A rank) parameter cache)
    (pack (six (succA A rank) parameter cache) (pairC A top stack))
  have same : addA A (succA A cache) rank = addA A cache (succA A rank) := by
    rw [pa_succ_add hPA, (basicLaws_of_model hPA).add_succ]
  rw [same] at ran atOutput
  refine ⟨lastTop, lastStack, ?_, atOutput⟩
  have first : Iterates (next parameter) (ofNatA A 1)
      (stateCode (succA A rank) cache top stack)
      (stateCode rank (succA A cache) (value .cantorian (succA A rank) parameter cache)
        (pack (six (succA A rank) parameter cache) (pairC A top stack))) :=
    OpenTuring.Arithmetic.BetaTraces.single hPA (next_successor hPA ..).symm
  simpa only [pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA] using
    Iteration.trans hPA first ran

theorem pack_above {P : A → Prop} {base stack : A} (values : List A)
    (permitted : ∀ value ∈ values, P value) (above : Above P base stack) :
    Above P base (pack values stack) :=
  packListC_invariant (P := fun _ w => Above P base w) values above
    (fun x hx => CantorStack.push hPA (permitted x hx))

theorem six_safe (rank parameter cache : A) (positive : ltA A (zeroA A) cache)
    (formula : A) (member : formula ∈ six rank parameter cache) : Safe formula := by
  change formula ∈ ([Calculus.Row.transitivity, .composition, .congruence,
    .extensional, .tester, .konst].map (fun row => value row rank parameter cache)) at member
  obtain ⟨row, inRows, equal⟩ := List.mem_map.mp member
  rw [← equal]
  apply safe_proof hPA
  apply generated_row hPA row rank parameter cache
  refine ⟨positive, ?_⟩
  intro same
  subst row
  simp at inRows

set_option maxHeartbeats 400000 in
/-- Generation always leaves a safe first item and a safe tail above the
unchanged exterior, including for an internally unbounded input rank. -/
theorem output_safe (parameter rank cache top stack base : A)
    (positive : ltA A (zeroA A) cache) (topSafe : Safe top)
    (stackSafe : Above Safe base stack) :
    Safe (fstC A (output hPA parameter rank cache top stack)) ∧
      Above Safe base (sndC A (output hPA parameter rank cache top stack)) := by
  have defined : Definable1 A (fun rank => ∀ cache top stack,
      ltA A (zeroA A) cache → Safe top → Above Safe base stack →
      Safe (fstC A (output hPA parameter rank cache top stack)) ∧
        Above Safe base (sndC A (output hPA parameter rank cache top stack))) := by
    apply FiniteDefinable.all
    apply FiniteDefinable.all
    apply FiniteDefinable.all
    have out : FiniteDefinableFunction L_arith A (fun xs : Fin 4 → A =>
        output hPA parameter (xs 0) (xs 1) (xs 2) (xs 3)) :=
      (output_defined hPA).app
        (gs := ![fun _ => parameter, fun xs => xs 0, fun xs => xs 1,
          fun xs => xs 2, fun xs => xs 3])
        (Fin.cases (.const parameter) (Fin.cases (.proj 0) (Fin.cases (.proj 1)
          (Fin.cases (.proj 2) (Fin.cases (.proj 3) (fun i => i.elim0))))))
    exact (definable_lt.app₂ (.const (zeroA A)) (.proj 1)).imp
      (((safe_defined hPA).reindex ![2]).imp
        ((CantorStack.defined hPA (safe_defined hPA) (.const base) (.proj 3)).imp
          (((safe_defined hPA).comp ((pa_definableFun1_fstC hPA).comp out)).and
            (CantorStack.defined hPA (safe_defined hPA) (.const base)
              ((pa_definableFun1_sndC hPA).comp out)))))
  refine Definable1.induction hPA defined ?_ ?_ rank cache top stack positive topSafe stackSafe
  · intro cache top stack positive topSafe stackSafe
    rw [output_zero hPA]
    let rows := six (zeroA A) parameter cache
    change Safe (fstC A (pairC A (value .transitivity (zeroA A) parameter cache)
        (pack rows.tail (pairC A top stack)))) ∧
      Above Safe base (sndC A (pairC A (value .transitivity (zeroA A) parameter cache)
        (pack rows.tail (pairC A top stack))))
    rw [pa_fstC_pairC hPA, pa_sndC_pairC hPA]
    have ok := six_safe hPA (zeroA A) parameter cache positive
    exact ⟨ok _ List.mem_cons_self, pack_above hPA rows.tail
      (fun x hx => ok x (List.mem_of_mem_tail hx)) (CantorStack.push hPA topSafe stackSafe)⟩
  · intro rank ih cache top stack positive topSafe stackSafe
    rw [output_successor hPA]
    apply ih (succA A cache)
      (value .cantorian (succA A rank) parameter cache)
      (pack (six (succA A rank) parameter cache) (pairC A top stack))
    · exact (pa_lt_succ_iff_le hPA).mpr (pa_zero_le hPA cache)
    · exact safe_proof hPA (generated_row hPA .cantorian _ _ _
        ⟨positive, fun _ => (pa_lt_succ_iff_le hPA).mpr (pa_zero_le hPA rank)⟩)
    · exact pack_above hPA _ (six_safe hPA _ _ _ positive)
        (CantorStack.push hPA topSafe stackSafe)

end NFCS149.ModelRows
