module
public import OpenTuring.SetTheory.Graphs.CardinalRemoval

/-! Adjoining one point to an internally represented injection. -/
@[expose] public section

namespace OpenTuring.SetTheory.Graphs

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem cardLE_insert {A B a b : V} (fresh : b ∉ B) (injection : A ≤# B) :
    insert a A ≤# insert b B := by
  classical
  obtain ⟨graph, function, unique⟩ := injection
  let output (x : V) := if x = a then b else value graph x
  have defined : ℒₛₑₜ-function₁[V] output :=
    conditional_definable (by definability) (by definability) (by definability)
  have edge (x : V) (hx : x ∈ A) := function_value_entry function hx
  have bounded (x : V) (hx : x ∈ A) : value graph x ∈ B :=
    (mem_of_mem_functions function (edge x hx)).2
  apply cardLE_of_definable output defined
  · intro x hx
    by_cases same : x = a
    · simp only [output, same, ite_true, mem_insert, true_or]
    · have inside : x ∈ A := (mem_insert.mp hx).resolve_left same
      exact mem_insert.mpr (.inr (by simpa only [output, same, ite_false] using bounded x inside))
  · intro x hx y hy equal
    by_cases xEq : x = a
    · by_cases yEq : y = a
      · exact xEq.trans yEq.symm
      · have same : b = value graph y := by simpa only [output, xEq, yEq, ite_true, ite_false] using equal
        exact (fresh (same.symm ▸ bounded y ((mem_insert.mp hy).resolve_left yEq))).elim
    · by_cases yEq : y = a
      · have same : value graph x = b := by simpa only [output, xEq, yEq, ite_true, ite_false] using equal
        exact (fresh (same ▸ bounded x ((mem_insert.mp hx).resolve_left xEq))).elim
      · have same : value graph x = value graph y := by
          simpa only [output, xEq, yEq, ite_false] using equal
        exact unique x y _ (same ▸ edge x ((mem_insert.mp hx).resolve_left xEq))
          (edge y ((mem_insert.mp hy).resolve_left yEq))

end OpenTuring.SetTheory.Graphs
