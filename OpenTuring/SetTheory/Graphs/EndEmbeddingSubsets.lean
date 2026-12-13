module
public import OpenTuring.SetTheory.Graphs.EndEmbedding

/-! Subset preservation descends along a surjection of the ground model. -/
public section
namespace OpenTuring.SetTheory.MembershipEndEmbedding
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type u} {M : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
variable [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭] (j : MembershipEndEmbedding V M)
local notation "f" => j.toEmbedding

@[expose] def PreservesSubsets (C : V) : Prop := ∀ A ⊆ f C, ∃ B ⊆ C, A = f B

theorem PreservesSubsets.of_surjection {C D q : V} (pres : j.PreservesSubsets C)
    (fn : q ∈ D ^ C) (onto : range q = D) : j.PreservesSubsets D := by
  intro A sub
  let pre := sep (f C) (fun x => ∃ y ∈ A, (⟨x, y⟩ₖ : M) ∈ f q) (by definability)
  have spec (x : M) : x ∈ pre ↔ x ∈ f C ∧ ∃ y ∈ A, (⟨x, y⟩ₖ : M) ∈ f q := mem_sep_iff
  obtain ⟨B, _, eq⟩ := pres pre (fun x hx => ((spec x).mp hx).1)
  let S := range (q ↾ B)
  have read (x : V) : x ∈ B ↔ f x ∈ pre := by rw [eq, j.mem_iff]
  have lift (y : V) : y ∈ S ↔ f y ∈ A := by
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := mem_range_iff.mp hy
      obtain ⟨xy, inB⟩ := kpair_mem_restrict_iff.mp hx
      obtain ⟨_, t, ht, xt⟩ := (spec _).mp ((read x).mp inB)
      let := IsFunction.of_mem (j.map_function fn)
      exact IsFunction.unique xt ((j.edge_iff q x y).mpr xy) ▸ ht
    · intro hy
      have inD := (j.mem_iff y D).mp (sub _ hy)
      obtain ⟨x, xy⟩ := mem_range_iff.mp (onto.symm ▸ inD)
      have inC := (mem_of_mem_functions fn xy).1
      have inB := (read x).mpr ((spec _).mpr ⟨(j.mem_iff x C).mpr inC, f y, hy, (j.edge_iff q x y).mpr xy⟩)
      exact mem_range_of_kpair_mem (kpair_mem_restrict_iff.mpr ⟨xy, inB⟩)
  refine ⟨S, fun y hy => (j.mem_iff y D).mp (sub _ ((lift y).mp hy)), mem_ext_iff.mpr fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨y, _, rfl⟩ := (j.mem_image_iff _ _).mp (sub _ hz)
    exact (j.mem_iff _ _).mpr ((lift y).mpr hz)
  · intro hz
    obtain ⟨y, hy, rfl⟩ := (j.mem_image_iff _ _).mp hz
    exact (lift y).mp hy

end OpenTuring.SetTheory.MembershipEndEmbedding
