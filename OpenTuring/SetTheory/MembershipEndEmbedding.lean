module
public import Mathlib.Logic.Embedding.Basic

/-! Membership end embeddings, independent of a set-theory axiom package. -/
@[expose] public section
namespace OpenTuring.SetTheory

/-- An injective map with no additional members in the image of an old set.
The membership relations and the two carrier universes are independent. -/
structure MembershipEndEmbedding (V : Type u) (W : Type v)
    [Membership V V] [Membership W W] extends V ↪ W where
  mem_image (y : W) (x : V) : y ∈ toFun x ↔ ∃ z ∈ x, y = toFun z

namespace MembershipEndEmbedding
variable {V : Type u} {W : Type v} {U : Type w}
variable [Membership V V] [Membership W W] [Membership U U]
variable (j : MembershipEndEmbedding V W)
local notation "f" => j.toEmbedding

theorem mem_image_iff (z : W) (x : V) : z ∈ f x ↔ ∃ y ∈ x, z = f y := j.mem_image z x

theorem mem_iff (x y : V) : f x ∈ f y ↔ x ∈ y := by
  rw [j.mem_image_iff]
  exact ⟨fun ⟨z, h, eq⟩ => (j.toEmbedding.injective eq).symm ▸ h, fun h => ⟨x, h, rfl⟩⟩

/-- Transport the defining property of any selected empty object. -/
theorem image_empty_of (a : V) (empty : ∀ x, x ∉ a) (z : W) : z ∉ f a := by
  rintro h
  obtain ⟨x, hx, _⟩ := (j.mem_image_iff z a).mp h
  exact empty x hx

/-- Transport insertion without presupposing a globally chosen insertion operation. -/
theorem image_insert_of (a b ab : V) (insert : ∀ x, x ∈ ab ↔ x = a ∨ x ∈ b) (z : W) :
    z ∈ f ab ↔ z = f a ∨ z ∈ f b := by
  rw [j.mem_image_iff z ab, j.mem_image_iff z b]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (insert x).mp hx with rfl | hx
    · exact .inl rfl
    · exact .inr ⟨x, hx, rfl⟩
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact ⟨a, (insert a).mpr (.inl rfl), rfl⟩
    · exact ⟨x, (insert x).mpr (.inr hx), rfl⟩

/-- Identify an image with any target object having exactly the transported members. -/
theorem map_of_members (ext : ∀ a b : W, (∀ z, z ∈ a ↔ z ∈ b) → a = b)
    (a : V) (b : W) (members : ∀ z, z ∈ b ↔ ∃ x ∈ a, z = f x) : f a = b :=
  ext _ _ fun z => (j.mem_image_iff z a).trans (members z).symm

theorem map_subset {a b : V} (sub : ∀ x, x ∈ a → x ∈ b) :
    ∀ z, z ∈ f a → z ∈ f b := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := (j.mem_image z a).mp hz
  exact (j.mem_iff x b).mpr (sub x hx)

/-- Identity and composition preserve the exact membership-image contract. -/
def identity (V : Type u) [Membership V V] : MembershipEndEmbedding V V where
  toEmbedding := Function.Embedding.refl V
  mem_image y _x := ⟨fun h => ⟨y, h, rfl⟩, fun ⟨_, h, eq⟩ => eq.symm ▸ h⟩

def comp (k : MembershipEndEmbedding W U) : MembershipEndEmbedding V U where
  toEmbedding := j.toEmbedding.trans k.toEmbedding
  mem_image z x := by
    change z ∈ k.toEmbedding (f x) ↔ ∃ a ∈ x, z = k.toEmbedding (f a)
    rw [k.mem_image_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (j.mem_image_iff y x).mp hy
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨f a, (j.mem_iff a x).mpr ha, rfl⟩

end MembershipEndEmbedding
end OpenTuring.SetTheory
