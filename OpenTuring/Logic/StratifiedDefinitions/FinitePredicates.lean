module

public import OpenTuring.Logic.StratifiedDefinitions

/-! Finite conjunctions and disjunctions of stratified predicates. The index
list is external finite syntax; it is compiled into a single finite formula.
-/
@[expose] public section
namespace OpenTuring.Theory.NF.Definable
variable {V : Type u} {E : V → V → Prop} [Nonempty V]
variable {ι : Type v} {n : Nat} {types : Fin n → Int}

/-- A proposition independent of the input assignment is represented by
truth or falsity. This does not add a predicate symbol to the language. -/
theorem proposition (p : Prop) : Definable E types (fun _ => p) := by
  classical
  by_cases holds : p
  · exact (falsity (E := E) (types := types)).not.congr
      (fun _ => ⟨fun _ => holds, fun _ impossible => impossible⟩)
  · exact (falsity (E := E) (types := types)).congr
      (fun _ => ⟨False.elim, holds⟩)

theorem list_any (indices : List ι) (P : ι → (Fin n → V) → Prop)
    (defined : ∀ i ∈ indices, Definable E types (P i)) :
    Definable E types (fun args => ∃ i ∈ indices, P i args) := by
  induction indices with
  | nil => exact (falsity (E := E) (types := types)).congr (fun _ => by simp)
  | cons i rest ih =>
      have tail := ih (fun j member => defined j (List.mem_cons_of_mem i member))
      apply ((defined i List.mem_cons_self).or tail).congr
      intro args
      constructor
      · rintro (head | ⟨j, member, property⟩)
        · exact ⟨i, List.mem_cons_self, head⟩
        · exact ⟨j, List.mem_cons_of_mem i member, property⟩
      · rintro ⟨j, member, property⟩
        rcases List.mem_cons.mp member with same | member
        · subst j; exact .inl property
        · exact .inr ⟨j, member, property⟩

theorem list_all (indices : List ι) (P : ι → (Fin n → V) → Prop)
    (defined : ∀ i ∈ indices, Definable E types (P i)) :
    Definable E types (fun args => ∀ i ∈ indices, P i args) := by
  have negated := list_any indices (fun i args => ¬P i args)
    (fun i member => (defined i member).not)
  apply negated.not.congr
  intro args
  classical
  simp only [not_exists, not_and, Classical.not_not] 

/-- A complete explicit finite enumeration eliminates a meta-level finite
universal quantifier into one ordinary finite conjunction. -/
theorem finite_all (indices : List ι) (complete : ∀ i, i ∈ indices)
    {P : ι → (Fin n → V) → Prop} (defined : ∀ i, Definable E types (P i)) :
    Definable E types (fun args => ∀ i, P i args) :=
  (list_all indices P (fun i _ => defined i)).congr
    (fun _ => ⟨fun h i => h i (complete i), fun h i _ => h i⟩)

end OpenTuring.Theory.NF.Definable
