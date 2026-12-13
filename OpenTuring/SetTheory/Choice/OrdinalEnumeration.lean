module
public import OpenTuring.SetTheory.Coding.SetAssignments
public import OpenTuring.SetTheory.Choice.FromChoice
public import Foundation.FirstOrder.SetTheory.Ordinal
public import Mathlib.Basic.ExistsUnique
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder

@[expose] public section

namespace OpenTuring.SetTheory.Choice
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.SetAssignments (at_defines at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs (atDef)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def firstIndexDef : SetTheorySemisentence 5 :=
  “B i y height p. i ∈ height ∧ y ∈ B ∧ !atDef p i y ∧
    ∀ j ∈ i, ∀ z ∈ B, ¬!atDef p j z”

private theorem firstIndex_eval (B i y height p : V) :
    firstIndexDef.Evalb ![B, i, y, height, p] ↔ i ∈ height ∧ y ∈ B ∧ (⟨i, y⟩ₖ : V) ∈ p ∧
      ∀ j ∈ i, ∀ z ∈ B, (⟨j, z⟩ₖ : V) ∉ p := by
  simp [firstIndexDef, at_defines.iff, at_iff_mem_kpair, Matrix.vec_single_eq_const]

/-- If every nonempty set has an ordinal enumeration, selecting each
fiber's first occurrence gives the Foundation choice axiom. -/
theorem choice_of_ordinal_enumerations
    (enumerates : ∀ A : V, IsNonempty A → ∃ α : Ordinal V, ∃ p ∈ A ^ (α : V), range p = A) :
    V↓[ℒₛₑₜ] ⊧ Axiom.choice := by
  apply (choice_iff_selectors (V := V)).mpr
  rintro F ⟨inhabited, disjoint⟩
  by_cases empty : F = ∅
  · exact ⟨∅, fun A hA => (not_mem_empty (empty ▸ hA)).elim⟩
  obtain ⟨A, hA⟩ := (ne_empty_iff_isNonempty.mp empty).nonempty
  obtain ⟨x, hx⟩ := (inhabited A hA).nonempty
  let Y := ⋃ˢ F
  obtain ⟨α, p, function, onto⟩ := enumerates Y ⟨x, mem_sUnion_iff.mpr ⟨A, hA, hx⟩⟩
  let height : V := α
  let first (B i y : V) := i ∈ (α : V) ∧ y ∈ B ∧ (⟨i, y⟩ₖ : V) ∈ p ∧
    ∀ j ∈ i, ∀ z ∈ B, (⟨j, z⟩ₖ : V) ∉ p
  have firstDef : ℒₛₑₜ-relation₃[V] first := by
    let args : Fin 5 → SetTheorySemiterm V 3 := ![#0, #1, #2, &height, &p]
    refine ⟨(Rew.embSubsts args) ▹ firstIndexDef, fun env => ?_⟩
    rw [Semiformula.eval_embSubsts]
    have values : Semiterm.val env id ∘ args = ![env 0, env 1, env 2, height, p] := by
      simp [args, Matrix.comp_vecCons', Matrix.vec_single_eq_const, Function.comp_def]
    simpa only [values, Semiformula.Evalb.eq_1] using firstIndex_eval (env 0) (env 1) (env 2) height p
  have withIndex : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => first (v 1) (v 0) (v 2)) :=
    firstDef.retraction ![1, 0, 2]
  have inFamily : (ℒₛₑₜ).Definable (fun v : Fin 2 → V => v 0 ∈ F) :=
    DefinableRel.comp (P := Membership.mem) (DefinableFunction.const F) (DefinableFunction.projection 0)
  let C := sep Y (fun y => ∃ B ∈ F, ∃ i, first B i y) (Definable.exs (inFamily.and (Definable.exs withIndex)))
  have read (y : V) : y ∈ C ↔ y ∈ Y ∧ ∃ B ∈ F, ∃ i, first B i y := by simp only [C, mem_sep_iff]
  refine ⟨C, fun B inF => ?_⟩
  let P (i : V) := i ∈ (α : V) ∧ ∃ z ∈ B, (⟨i, z⟩ₖ : V) ∈ p
  have defined : ℒₛₑₜ-predicate[V] P := by unfold P; definability
  obtain ⟨z, hz⟩ := (inhabited B inF).nonempty
  have hzY : z ∈ Y := mem_sUnion_iff.mpr ⟨B, inF, hz⟩
  obtain ⟨i, edge⟩ := mem_range_iff.mp (onto.symm ▸ hzY)
  have iIn := (mem_of_mem_functions function edge).1
  obtain ⟨a, ⟨aIn, y, hy, atY⟩, least⟩ := exists_minimal P defined
    ⟨(IsOrdinal.of_mem iIn).toOrdinal, iIn, z, hz, edge⟩
  have chosen : first B (a : V) y := ⟨aIn, hy, atY, fun j earlier t inB entry =>
    not_lt_of_ge (least (IsOrdinal.of_mem earlier).toOrdinal
      ⟨α.ordinal.toIsTransitive.transitive _ aIn j earlier, t, inB, entry⟩) earlier⟩
  refine ⟨y, ⟨(read y).mpr ⟨mem_sUnion_iff.mpr ⟨B, inF, hy⟩, B, inF, a, chosen⟩, hy⟩, ?_⟩
  rintro w ⟨inC, inB⟩
  obtain ⟨_, D, inD, j, jIn, wIn, atW, noEarlier⟩ := (read w).mp inC
  have same : D = B := disjoint D inD B inF ⟨w, wIn, inB⟩
  subst D
  let b := (IsOrdinal.of_mem jIn).toOrdinal
  have later : a ≤ b := least b ⟨jIn, w, inB, atW⟩
  have earlier : b ≤ a := le_of_not_gt fun low => noEarlier a low y hy atY
  have eq : (a : V) = j := congrArg Ordinal.val (le_antisymm later earlier)
  exact (exists_unique_of_mem_function function j jIn).unique atW (eq ▸ atY)


end OpenTuring.SetTheory.Choice
