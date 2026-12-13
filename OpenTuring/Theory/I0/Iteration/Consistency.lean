module
public import OpenTuring.Theory.I0.Iteration.RankModel
public import OpenTuring.Theory.I0.Iteration.Limit.NoNewDiagonalSubsets

public section

open OpenTuring.SetTheory.Classes (base_in_class)

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.Theory.I0.Iteration

theorem no_new_diagonal_subsets (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    ForwardConsistency.NoNewDiagonalSubsets V := by
  intro height κ W X U graph history square Y k w closed choice pairs onto start each carrier transitive ident
  letI := class_zf Y
  let D := ℘ (basePoint Y)
  intro fn edges a sub constructed
  exact (ident a).mp (w.no_new_diagonal_subsets closed (w.carrier_clock_of_choice choice pairs onto) pairs onto start each carrier
    ((ident Y).mpr (base_in_class Y)) ((ident D.val).mpr D.property) fn
    (fun x hx y => (OpenTuring.SetTheory.Coding.SetAssignments.at_iff_mem_kpair k x y).symm.trans (edges x hx y)) sub constructed)

theorem rank_choice_consistency_of_i0 : Consistent OpenTuring.Theory.I0.zfcI0 → Consistent OpenTuring.SetTheory.Rank.rankChoiceTheory :=
  ForwardConsistency.relative no_new_diagonal_subsets

end OpenTuring.Theory.I0.Iteration
