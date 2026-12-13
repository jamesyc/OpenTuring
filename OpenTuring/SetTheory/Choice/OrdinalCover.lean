module
public import OpenTuring.SetTheory.Graphs.FunctionFamilies
public import OpenTuring.SetTheory.Collapse.OrdinalOrder

@[expose] public section
namespace OpenTuring.SetTheory.Choice
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem product_surjection {D X f : V} (function : f ∈ X ^ D) (onto : range f = X) (Y : V) :
    ∃ p ∈ (X ×ˢ Y) ^ (D ×ˢ Y), range p = X ×ˢ Y := by
  let isEntry (p : V) := ∃ i x t : V, p = (⟨(⟨i, t⟩ₖ : V), ⟨x, t⟩ₖ⟩ₖ : V) ∧ (⟨i, x⟩ₖ : V) ∈ f
  let graph := sep ((D ×ˢ Y) ×ˢ (X ×ˢ Y)) isEntry (by unfold isEntry; definability)
  have read (p : V) : p ∈ graph ↔ p ∈ (D ×ˢ Y) ×ˢ (X ×ˢ Y) ∧ isEntry p := by simp only [graph, mem_sep_iff]
  have edge {i x t : V} (atX : (⟨i, x⟩ₖ : V) ∈ f) (inside : t ∈ Y) :
      (⟨(⟨i, t⟩ₖ : V), ⟨x, t⟩ₖ⟩ₖ : V) ∈ graph := by
    obtain ⟨hi, hx⟩ := mem_of_mem_functions function atX
    exact (read _).mpr ⟨mem_prod_iff.mpr ⟨_, mem_prod_iff.mpr ⟨i, hi, t, inside, rfl⟩,
      _, mem_prod_iff.mpr ⟨x, hx, t, inside, rfl⟩, rfl⟩, i, x, t, rfl, atX⟩
  have valid : graph ∈ (X ×ˢ Y) ^ (D ×ˢ Y) := by
    apply mem_function.intro (fun p hp => ((read p).mp hp).1)
    intro a inA
    obtain ⟨i, hi, t, ht, rfl⟩ := mem_prod_iff.mp inA
    obtain ⟨x, _, atX⟩ := exists_of_mem_function function i hi
    refine ⟨⟨x, t⟩ₖ, edge atX ht, fun b candidate => ?_⟩
    obtain ⟨_, j, y, u, shape, atY⟩ := (read _).mp candidate
    obtain ⟨index, result⟩ := kpair_inj shape
    obtain ⟨sameI, sameT⟩ := kpair_inj index
    subst j
    subst u
    subst b
    letI := IsFunction.of_mem function
    exact congrArg (fun w : V => (⟨w, t⟩ₖ : V)) (IsFunction.unique atY atX)
  refine ⟨graph, valid, mem_ext_iff.mpr fun p => ?_⟩
  constructor
  · intro found
    obtain ⟨q, assigned⟩ := mem_range_iff.mp found
    exact (mem_of_mem_functions valid assigned).2
  · intro inProduct
    obtain ⟨x, hx, t, ht, rfl⟩ := mem_prod_iff.mp inProduct
    obtain ⟨i, atX⟩ := mem_range_iff.mp (onto.symm ▸ hx)
    exact mem_range_of_kpair_mem (edge atX ht)

theorem compose_onto {A B f g : V} (right : g ∈ B ^ A)
    (leftOnto : range f = A) (rightOnto : range g = B) : range (compose f g) = B := by
  apply mem_ext_iff.mpr
  intro b
  constructor
  · intro found
    obtain ⟨_, entry⟩ := mem_range_iff.mp found
    obtain ⟨_, _, edge⟩ := kpair_mem_compose_iff.mp entry
    exact (mem_of_mem_functions right edge).2
  · intro inB
    obtain ⟨a, atB⟩ := mem_range_iff.mp (rightOnto.symm ▸ inB)
    obtain ⟨d, atA⟩ := mem_range_iff.mp (leftOnto.symm ▸ (mem_of_mem_functions right atB).1)
    exact mem_range_of_kpair_mem (kpair_mem_compose_iff.mpr ⟨a, atA, atB⟩)

def OrdinalCover (C A : V) : Prop := ∃ α : Ordinal V, ∃ f ∈ A ^ (C ×ˢ (α : V)), range f = A

def CoverCode (C A code : V) : Prop := IsOrdinal (kpair.π₁ code) ∧
  kpair.π₂ code ∈ A ^ (C ×ˢ kpair.π₁ code) ∧ range (kpair.π₂ code) = A

theorem coverCode_definable : ℒₛₑₜ-relation₃[V] (CoverCode : V → V → V → Prop) := by
  unfold CoverCode
  definability

theorem CoverCode.cover {C A p : V} (pCode : CoverCode C A p) : OrdinalCover C A :=
  ⟨pCode.1.toOrdinal, _, pCode.2.1, pCode.2.2⟩

theorem OrdinalCover.exists_code {C A : V} (cover : OrdinalCover C A) : ∃ p, CoverCode C A p := by
  obtain ⟨α, f, fn, onto⟩ := cover
  exact ⟨⟨(α : V), f⟩ₖ, by simpa only [CoverCode, kpair.π₁_kpair, kpair.π₂_kpair] using
    (show IsOrdinal (α : V) ∧ f ∈ A ^ (C ×ˢ (α : V)) ∧ range f = A from ⟨α.ordinal, fn, onto⟩)⟩

theorem OrdinalCover.comp {C A B f : V} (first : OrdinalCover C A) (graph : f ∈ B ^ A) (onto : range f = B) :
    OrdinalCover C B := by
  obtain ⟨α, g, fn, same⟩ := first
  exact ⟨α, compose g f, compose_function fn graph, compose_onto graph same onto⟩

/-- Retract onto a nonempty subset by mapping other points to one
fixed member of that subset. -/
theorem subset_retraction {A B : V} (included : B ⊆ A)
    (inhabited : IsNonempty B) : ∃ f ∈ B ^ A, range f = B := by
  obtain ⟨seed, inB⟩ := inhabited.nonempty
  let selects (x y : V) := (x ∈ B ∧ y = x) ∨ (x ∉ B ∧ y = seed)
  have defined : ℒₛₑₜ-relation[V] selects := by unfold selects; definability
  have total (x : V) (_ : x ∈ A) : ∃! y, selects x y := by
    by_cases hx : x ∈ B
    · exact ⟨x, .inl ⟨hx, rfl⟩, fun y h => (h.resolve_right fun other => other.1 hx).2⟩
    · exact ⟨seed, .inr ⟨hx, rfl⟩, fun y h => (h.resolve_left fun other => hx other.1).2⟩
  have output (x : V) (_ : x ∈ A) (y : V) (h : selects x y) : y ∈ B := by
    rcases h with ⟨hx, rfl⟩ | ⟨_, rfl⟩
    · exact hx
    · exact inB
  obtain ⟨f, graph, entry⟩ := relation_graph_exists A B selects defined total output
  refine ⟨f, graph, mem_ext_iff.mpr fun x => ?_⟩
  constructor
  · intro hasValue
    obtain ⟨y, edge⟩ := mem_range_iff.mp hasValue
    exact (mem_of_mem_functions graph edge).2
  · intro present
    exact mem_range_of_kpair_mem ((entry x (included x present) x).mpr (.inl ⟨present, rfl⟩))

theorem OrdinalCover.subset {C A B : V} (cover : OrdinalCover C A) (included : B ⊆ A)
    (inhabited : IsNonempty B) : OrdinalCover C B := by
  obtain ⟨_, graph, onto⟩ := subset_retraction included inhabited
  exact cover.comp graph onto

end OpenTuring.SetTheory.Choice
