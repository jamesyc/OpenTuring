module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingOuterCuts

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def visibleCuts (C W : V) : Prop :=
  ∀ i, i ∈ C ↔ i ∈ domain W ∧ value (flags W) i ≠ ∅

private def visibleCutsDef : SetTheorySemisentence 2 :=
  “C W. ∃ a b flags D, !ordersDef a W ∧ !ordersDef b a ∧ !ordersDef flags b ∧ !domain.dfn D W ∧
    ∀ i, i ∈ C ↔ i ∈ D ∧ ∃ z, !value.dfn z flags i ∧ ¬!isEmpty z”

private theorem visibleCuts_defines : ℒₛₑₜ-relation[V] visibleCuts via visibleCutsDef := by
  have empty : Defined (fun e : Fin 1 → V => e 0 = ∅) isEmpty :=
    .mk fun e => by simpa [isEmpty,SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := e 0))
  exact .mk fun e => by simp [visibleCutsDef,visibleCuts,flags,orders_defines.iff,domain.defined.iff,
    value.defined.iff,empty.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private theorem visibleCuts_of_inverse (W : V) (inverse : domain W ∉ finalCuts W) :
    visibleCuts (finalCuts W) W := by
  have absent : directFlag (domain W) (⋃ˢ range (priorCutoffs W)) = ∅ := by
    by_contra flag
    exact inverse ((cutSet_reads _ _ _ _).mpr (.inr ⟨rfl,flag⟩))
  intro i
  rw [finalCuts,cutSet_reads,absent]
  simp

/-- On an inverse horizon, fixing the outer schedule fixes its support
set. The same map sends each prefix order to the order at the image
index, including the full order at a fixed horizon. -/
theorem outer_master_action {j : V → V} (elem : Elementary (· ∈ ·) j) {W : V}
    (fixed : j W = W) (inverse : domain W ∉ finalCuts W) (a : V) :
    j (limitPoset (posets (posets W)) (finalCuts W) a) =
      limitPoset (posets (posets W)) (finalCuts W) (j a) ∧
    j (limitOrder (posets (posets W)) (orders (posets W)) (finalCuts W) a) =
      limitOrder (posets (posets W)) (orders (posets W)) (finalCuts W) (j a) := by
  have cols : j (posets W) = posets W := (SetTheoryMap.preservesFunction elem posets_defines ![W]).trans (congrArg posets fixed)
  have S : j (posets (posets W)) = posets (posets W) :=
    (SetTheoryMap.preservesFunction elem posets_defines ![posets W]).trans (congrArg posets cols)
  have O : j (orders (posets W)) = orders (posets W) :=
    (SetTheoryMap.preservesFunction elem orders_defines ![posets W]).trans (congrArg orders cols)
  have old := visibleCuts_of_inverse W inverse
  have image := (SetTheoryMap.relation elem visibleCuts_defines ![finalCuts W,W]).mp old
  change visibleCuts (j (finalCuts W)) (j W) at image
  rw [fixed] at image
  have C : j (finalCuts W) = finalCuts W := mem_ext_iff.mpr fun i => (image i).trans (old i).symm
  have P := SetTheoryMap.preservesFunction elem limitPoset_defines ![posets (posets W),finalCuts W,a]
  have orderDef : ℒₛₑₜ-function₄[V] limitOrder via limitOrderDef := limitOrder_defines
  have R := SetTheoryMap.preservesFunction elem orderDef ![posets (posets W),orders (posets W),finalCuts W,a]
  constructor
  · change j (limitPoset (posets (posets W)) (finalCuts W) a) =
      limitPoset (j (posets (posets W))) (j (finalCuts W)) (j a) at P
    rwa [S,C] at P
  · change j (limitOrder (posets (posets W)) (orders (posets W)) (finalCuts W) a) =
      limitOrder (j (posets (posets W))) (j (orders (posets W))) (j (finalCuts W)) (j a) at R
    rwa [S,O,C] at R

theorem topThread_elementary {j : V → V} (elem : Elementary (· ∈ ·) j) (a : V) :
    j (topThread a) = topThread (j a) := by
  have empty : j (∅ : V) = ∅ := isEmpty_iff_eq_empty.mp
    ((SetTheoryMap.relation elem SetTheory.IsEmpty.defined ![(∅ : V)]).mp (by simp))
  have single : j ({(∅ : V)} : V) = ({(∅ : V)} : V) := by
    have map := SetTheoryMap.preservesFunction elem singleton.defined ![(∅ : V)]
    change j ({(∅ : V)} : V) = ({j (∅ : V)} : V) at map
    rwa [empty] at map
  have map := SetTheoryMap.preservesFunction elem prod.defined ![a,({(∅ : V)} : V)]
  change j (topThread a) = j a ×ˢ j ({(∅ : V)} : V) at map
  simpa only [single,topThread] using map

end OpenTuring.SetTheory.Forcing.Iteration
