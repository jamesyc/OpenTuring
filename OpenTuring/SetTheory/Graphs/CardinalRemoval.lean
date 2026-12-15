module
public import OpenTuring.SetTheory.Graphs.CardinalOperations
public import OpenTuring.SetTheory.Graphs.FunctionFamilies
public import OpenTuring.SetTheory.Graphs.Conditional

/-! Removing one point from the domain and codomain of an internal
injection.  The repaired graph swaps the image of the removed point. -/
@[expose] public section

namespace OpenTuring.SetTheory.Graphs

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem cardLE_remove_insert {A B a b : V} (aFresh : a ∉ A)
    (injection : insert a A ≤# insert b B) : A ≤# B := by
  classical
  obtain ⟨graph, function, unique⟩ := injection
  have aIn : a ∈ insert a A := by simp
  have atA := function_value_entry function aIn
  have aValue : value graph a ∈ insert b B := (mem_of_mem_functions function atA).2
  let output (x : V) := if value graph x = b then value graph a else value graph x
  have outputDef : ℒₛₑₜ-function₁[V] output :=
    conditional_definable (by definability) (by definability) (by definability)
  have edge (x : V) (hx : x ∈ A) : (⟨x, value graph x⟩ₖ : V) ∈ graph :=
    function_value_entry function (mem_insert.mpr (.inr hx))
  have valueUnique {x y : V} (hx : x ∈ insert a A) (hy : y ∈ insert a A)
      (same : value graph x = value graph y) : x = y :=
    unique x y (value graph y) (same ▸ function_value_entry function hx)
      (function_value_entry function hy)
  apply cardLE_of_definable output outputDef
  · intro x hx
    by_cases removed : value graph x = b
    · have other : value graph a ≠ b := by
        intro also
        have equal := valueUnique (mem_insert.mpr (.inr hx)) aIn (removed.trans also.symm)
        exact aFresh (equal ▸ hx)
      simpa only [output, ite_eq_left_iff, removed, ite_true] using
        (mem_insert.mp aValue).resolve_left other
    · simpa only [output, removed, ite_false] using
        (mem_insert.mp (mem_of_mem_functions function (edge x hx)).2).resolve_left removed
  · intro x hx y hy same
    by_cases xRemoved : value graph x = b
    · by_cases yRemoved : value graph y = b
      · exact valueUnique (mem_insert.mpr (.inr hx)) (mem_insert.mpr (.inr hy))
          (xRemoved.trans yRemoved.symm)
      · have values : value graph a = value graph y := by
          simpa only [output, xRemoved, yRemoved, ite_true, ite_false] using same
        exact (aFresh ((valueUnique aIn (mem_insert.mpr (.inr hy)) values).symm ▸ hy)).elim
    · by_cases yRemoved : value graph y = b
      · have values : value graph x = value graph a := by
          simpa only [output, xRemoved, yRemoved, ite_true, ite_false] using same
        exact (aFresh (valueUnique (mem_insert.mpr (.inr hx)) aIn values ▸ hx)).elim
      · apply valueUnique (mem_insert.mpr (.inr hx)) (mem_insert.mpr (.inr hy))
        simpa only [output, xRemoved, yRemoved, ite_false] using same

end OpenTuring.SetTheory.Graphs
