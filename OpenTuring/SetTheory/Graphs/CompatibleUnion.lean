module
public import OpenTuring.SetTheory.Graphs.ReverseGraph

/-! Union of compatible represented functions and injections. -/
@[expose] public section

namespace OpenTuring.SetTheory.Graphs

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

theorem compatible_union_function {first second : V} (one : IsFunction first) (two : IsFunction second)
    (agree : ∀ x y z, (⟨x, y⟩ₖ : V) ∈ first → (⟨x, z⟩ₖ : V) ∈ second → y = z) :
    IsFunction (first ∪ second) := by
  let _ := one
  let _ := two
  apply IsFunction.of_mem (X := domain first ∪ domain second) (Y := range first ∪ range second)
  apply mem_function.intro
  · intro p member
    rcases mem_union_iff.mp member with firstIn | secondIn
    · obtain ⟨x, y, rfl⟩ := IsFunction.mem_eq_kpair firstIn
      exact mem_prod_iff.mpr ⟨x, mem_union_iff.mpr (.inl (mem_domain_of_kpair_mem firstIn)),
        y, mem_union_iff.mpr (.inl (mem_range_of_kpair_mem firstIn)), rfl⟩
    · obtain ⟨x, y, rfl⟩ := IsFunction.mem_eq_kpair secondIn
      exact mem_prod_iff.mpr ⟨x, mem_union_iff.mpr (.inr (mem_domain_of_kpair_mem secondIn)),
        y, mem_union_iff.mpr (.inr (mem_range_of_kpair_mem secondIn)), rfl⟩
  · intro x member
    rcases mem_union_iff.mp member with firstIn | secondIn
    · obtain ⟨y, edge⟩ := mem_domain_iff.mp firstIn
      refine ⟨y, mem_union_iff.mpr (.inl edge), ?_⟩
      intro z other
      exact (mem_union_iff.mp other).elim (fun hit => IsFunction.unique hit edge)
        (fun hit => (agree x y z edge hit).symm)
    · obtain ⟨y, edge⟩ := mem_domain_iff.mp secondIn
      refine ⟨y, mem_union_iff.mpr (.inr edge), ?_⟩
      intro z other
      exact (mem_union_iff.mp other).elim (fun hit => agree x z y hit edge)
        (fun hit => IsFunction.unique hit edge)

theorem compatible_union_injective {first second : V} (one : Injective first) (two : Injective second)
    (agree : ∀ x y z, (⟨x, z⟩ₖ : V) ∈ first → (⟨y, z⟩ₖ : V) ∈ second → x = y) :
    Injective (first ∪ second) := by
  intro x y z firstEdge secondEdge
  rcases mem_union_iff.mp firstEdge with firstIn | secondIn
  · exact (mem_union_iff.mp secondEdge).elim (fun hit => one x y z firstIn hit)
      (fun hit => agree x y z firstIn hit)
  · exact (mem_union_iff.mp secondEdge).elim (fun hit => (agree y x z hit secondIn).symm)
      (fun hit => two x y z secondIn hit)

end OpenTuring.SetTheory.Graphs
