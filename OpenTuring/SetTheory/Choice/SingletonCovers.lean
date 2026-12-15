module
public import OpenTuring.SetTheory.Choice.CodedTupleCover

/-! Ordinal covers over a singleton carrier.  These need no object-model
choice principle and can be used in uniform hierarchy constructions. -/
@[expose] public section

namespace OpenTuring.SetTheory.Choice

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Collapse
open OpenTuring.SetTheory.Coding.FormulaWords

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem one_nonempty : IsNonempty (1 : V) := ⟨0, zero_mem_one⟩

theorem one_square_chart :
    ∃ pairs ∈ ((1 : V) ×ˢ (1 : V)) ^ (1 : V),
      range pairs = (1 : V) ×ˢ (1 : V) := by
  let F (_ : V) := (⟨(0 : V), 0⟩ₖ : V)
  have defined : ℒₛₑₜ-function₁[V] F := by unfold F; definability
  let pairs := functionGraphOver (1 : V) F defined
  have bound (x : V) (_ : x ∈ (1 : V)) : F x ∈ (1 : V) ×ˢ (1 : V) :=
    mem_prod_iff.mpr ⟨0, zero_mem_one, 0, zero_mem_one, rfl⟩
  have graph : pairs ∈ ((1 : V) ×ˢ (1 : V)) ^ (1 : V) :=
    functionGraphOver_function _ _ F defined bound
  refine ⟨pairs, graph, mem_ext_iff.mpr fun y => ?_⟩
  constructor
  · rintro hy
    obtain ⟨x, edge⟩ := mem_range_iff.mp hy
    exact (mem_of_mem_functions graph edge).2
  · intro hy
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hy
    have a0 : a = 0 := by simpa [one_def, zero_def] using ha
    have b0 : b = 0 := by simpa [one_def, zero_def] using hb
    subst a
    subst b
    exact mem_range_of_kpair_mem
      ((functionGraphOver_apply _ F defined 0 _).mpr ⟨zero_mem_one, rfl⟩)

theorem one_tuple_cover :
    ∃ code, CoverCode (1 : V) (tupleUniverse (1 : V)) code := by
  let one := (⊥ : Ordinal V).succ
  obtain ⟨δ, f, graph, onto, _⟩ := finiteSequenceListing_spec one
  have target : finiteSequences (one : V) = tupleUniverse (1 : V) := by
    change historySpace (ω : V) (one : V) = tupleUniverse (1 : V)
    rw [← tupleUniverse_eq_histories]
    rfl
  exact ⟨coverComposeCode (coverOrdinalCode 1 δ) f,
    target ▸ coverComposeCode_spec (coverOrdinalCode_spec 1 one_nonempty δ) graph onto⟩

/-- Turn a singleton-carrier cover into a single ordinal enumeration by
the library's canonical enumeration of an ordinal product. -/
theorem CoverCode.one_enumeration {A code : V}
    (cover : CoverCode (1 : V) A code) :
    ∃ α : Ordinal V, ∃ f ∈ A ^ (α : V), range f = A := by
  obtain ⟨α, f, graph, onto⟩ :=
    ordinal_product_enumeration (⊥ : Ordinal V).succ cover.1.toOrdinal
  exact ⟨α, compose f (kpair.π₂ code), compose_function graph cover.2.1,
    compose_onto cover.2.1 onto cover.2.2⟩

theorem OrdinalCover.one_enumeration {A : V} (cover : OrdinalCover (1 : V) A) :
    ∃ α : Ordinal V, ∃ f ∈ A ^ (α : V), range f = A := by
  obtain ⟨code, spec⟩ := cover.exists_code
  exact spec.one_enumeration

end OpenTuring.SetTheory.Choice
