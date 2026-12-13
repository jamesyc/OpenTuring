module
public import OpenTuring.SetTheory.MembershipEndEmbedding
public import Foundation.FirstOrder.SetTheory.Ordinal

/-! Foundation set-operation specializations. Empty sets use BST; the Foundation successor,
infinity and omega APIs use Zermelo set theory. Replacement and choice are not assumed. -/
@[expose] public section
namespace OpenTuring.SetTheory
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace MembershipEndEmbedding
variable {V : Type u} {W : Type v} [SetStructure V] [SetStructure W]
variable (j : MembershipEndEmbedding V W)
local notation "f" => j.toEmbedding

theorem map_ordinal (x : V) (ord : IsOrdinal x) : IsOrdinal (f x) := by
  apply isOrdinal_iff.mpr
  refine ⟨⟨?_⟩,?_⟩
  · intro y hy z hz
    obtain ⟨a,ha,rfl⟩ := (j.mem_image_iff y x).mp hy
    obtain ⟨b,hb,rfl⟩ := (j.mem_image_iff z a).mp hz
    exact (j.mem_iff b x).mpr (ord.transitive a ha b hb)
  · intro y hy z hz
    obtain ⟨a,ha,rfl⟩ := (j.mem_image_iff y x).mp hy
    obtain ⟨b,hb,rfl⟩ := (j.mem_image_iff z x).mp hz
    rcases ord.trichotomy a ha b hb with ab | rfl | ba
    · exact .inl ((j.mem_iff a b).mpr ab)
    · exact .inr (.inl rfl)
    · exact .inr (.inr ((j.mem_iff b a).mpr ba))

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧]

theorem image_empty (z : W) : z ∉ f ∅ :=
  j.image_empty_of ∅ (fun _ => not_mem_empty) z

section BasicOperations
variable [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧]

theorem map_empty : f ∅ = (∅ : W) := mem_ext_iff.mpr fun z => ⟨fun h => (j.image_empty z h).elim,fun h => (not_mem_empty h).elim⟩

end BasicOperations

variable [V↓[ℒₛₑₜ] ⊧* 𝗭]

omit [V↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧] in
theorem image_succ (x : V) (z : W) : z ∈ f (succ x) ↔ z = f x ∨ z ∈ f x :=
  j.image_insert_of x x (succ x) (fun _ => mem_succ_iff) z

/-- The image of omega is an inductive set. This only needs
extensionality in the extension, so it proves the infinity axiom
before the target's ZF instance exists. -/
theorem infinity_witness (ext : ∀ a b : W, (∀ z, z ∈ a ↔ z ∈ b) → a = b) :
    (∀ e : W, (∀ z, z ∉ e) → e ∈ f (ω : V)) ∧
    (∀ x ∈ f (ω : V), ∀ y : W, (∀ z, z ∈ y ↔ z = x ∨ z ∈ x) → y ∈ f (ω : V)) := by
  constructor
  · intro e empty
    have same := ext e (f ∅) fun z => ⟨fun h => (empty z h).elim,fun h => (j.image_empty z h).elim⟩
    exact same.symm ▸ (j.mem_iff ∅ ω).mpr empty_mem_ω
  · intro x hx y step
    obtain ⟨a,ha,rfl⟩ := (j.mem_image_iff x ω).mp hx
    have same := ext y (f (succ a)) fun z => (step z).trans (j.image_succ a z).symm
    exact same.symm ▸ (j.mem_iff (succ a) ω).mpr (ω_succ_closed ha)

include j in
theorem models_infinity [Nonempty W] (ext : ∀ a b : W, (∀ z, z ∈ a ↔ z ∈ b) → a = b) :
    W↓[ℒₛₑₜ] ⊧ “∃ I, (∀ e, !isEmpty e → e ∈ I) ∧ (∀ x ∈ I, ∀ y, !isSucc y x → y ∈ I)” := by
  simpa [models_iff,isEmpty,isSucc,Rew.q_subst,Matrix.comp_vecCons',Function.comp_def] using
    (show ∃ I : W, (∀ e : W, (∀ z, z ∉ e) → e ∈ I) ∧
      (∀ x ∈ I, ∀ y : W, (∀ z, z ∈ y ↔ z = x ∨ z ∈ x) → y ∈ I) from ⟨f (ω : V),j.infinity_witness ext⟩)

variable [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭]

omit [V↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧] in
theorem map_succ (x : V) : f (succ x) = succ (f x) :=
  mem_ext_iff.mpr fun z => (j.image_succ x z).trans mem_succ_iff.symm

theorem map_omega : f (ω : V) = (ω : W) := by
  have inductiveSet : IsInductive (f (ω : V)) := by
    refine ⟨j.map_empty ▸ (j.mem_iff ∅ ω).mpr empty_mem_ω, ?_⟩
    intro x member
    obtain ⟨n,hn,rfl⟩ := (j.mem_image_iff x ω).mp member
    exact (j.map_succ n) ▸ (j.mem_iff (succ n) ω).mpr (ω_succ_closed hn)
  let := j.map_ordinal (ω : V) inferInstance
  rcases IsOrdinal.subset_iff.mp inductiveSet.ω_subset with eq | inside
  · exact eq.symm
  obtain ⟨n,hn,eq⟩ := (j.mem_image_iff (ω : W) (ω : V)).mp inside
  have cases : ∀ n ∈ (ω : V), n = ∅ ∨ ∃ m, n = succ m := by
    apply naturalNumber_induction
    · definability
    · exact .inl zero_def
    · exact fun m _ _ => .inr ⟨m,rfl⟩
  rcases cases n hn with rfl | ⟨m,rfl⟩
  · exact False.elim (not_mem_empty ((eq.trans j.map_empty) ▸ (empty_mem_ω (V := W))))
  · have equal : (ω : W) = succ (f m) := eq.trans (j.map_succ m)
    have member : f m ∈ (ω : W) := equal.symm ▸ mem_succ_self _
    exact False.elim (mem_irrefl (ω : W) (equal.symm ▸ ω_succ_closed member))

end MembershipEndEmbedding
end OpenTuring.SetTheory
