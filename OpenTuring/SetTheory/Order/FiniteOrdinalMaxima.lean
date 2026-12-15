module
public import OpenTuring.SetTheory.Order.FiniteInduction

/-! Maximum and minimum elements of represented ordinal families.  The
finite-maximum proof uses internal adjunction induction. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem finite_ordinals_maximum {S : V} (finite : InternallyFinite S)
    (ordinals : ∀ x ∈ S, IsOrdinal x) :
    S = ∅ ∨ ∃ maximum ∈ S, ∀ x ∈ S, x ⊆ maximum := by
  let P (S : V) := (∀ x ∈ S, IsOrdinal x) →
    S = ∅ ∨ ∃ maximum ∈ S, ∀ x ∈ S, x ⊆ maximum
  have defined : ℒₛₑₜ-predicate[V] P := by unfold P; definability
  have result : P S := by
    apply finite.induction defined (fun _ => .inl rfl)
    intro A _ previous a allOrdinals
    have oldOrdinals : ∀ x ∈ A, IsOrdinal x :=
      fun x member => allOrdinals x (mem_insert.mpr (.inr member))
    have aOrdinal := allOrdinals a (mem_insert.mpr (.inl rfl))
    rcases previous oldOrdinals with empty | ⟨m, mIn, greatest⟩
    · refine .inr ⟨a, mem_insert.mpr (.inl rfl), ?_⟩
      intro x member
      rcases mem_insert.mp member with same | old
      · exact same.symm ▸ subset_refl a
      · exact (not_mem_empty (empty ▸ old)).elim
    · rcases le_total (oldOrdinals m mIn).toOrdinal aOrdinal.toOrdinal with before | after
      · refine .inr ⟨a, mem_insert.mpr (.inl rfl), ?_⟩
        intro x member
        rcases mem_insert.mp member with same | old
        · exact same.symm ▸ subset_refl a
        · exact subset_trans (greatest x old) before
      · refine .inr ⟨m, mem_insert.mpr (.inr mIn), ?_⟩
        intro x member
        rcases mem_insert.mp member with same | old
        · exact same.symm ▸ after
        · exact greatest x old
  exact result ordinals

theorem finite_ordinals_union_member {S : V} (finite : InternallyFinite S)
    (ordinals : ∀ x ∈ S, IsOrdinal x) (populated : IsNonempty S) : (⋃ˢ S) ∈ S := by
  rcases finite_ordinals_maximum finite ordinals with empty | ⟨m, mIn, greatest⟩
  · obtain ⟨x, member⟩ := populated.nonempty
    exact (not_mem_empty (empty ▸ member)).elim
  · have same : (⋃ˢ S) = m := by
      apply SetTheory.subset_antisymm
      · intro x member
        obtain ⟨a, aIn, xIn⟩ := mem_sUnion_iff.mp member
        exact greatest a aIn x xIn
      · exact subset_sUnion_of_mem mIn
    exact same.symm ▸ mIn

theorem ordinals_minimum {S : V} (ordinals : ∀ x ∈ S, IsOrdinal x) (populated : IsNonempty S) :
    ∃ minimum ∈ S, ∀ x ∈ S, minimum ⊆ x := by
  obtain ⟨seed, seedIn⟩ := populated.nonempty
  obtain ⟨a, member, least⟩ := exists_minimal (fun x : V => x ∈ S) (by definability)
    ⟨(ordinals seed seedIn).toOrdinal, seedIn⟩
  exact ⟨a, member, fun x xIn => least (ordinals x xIn).toOrdinal xIn⟩

end OpenTuring.SetTheory.Order
