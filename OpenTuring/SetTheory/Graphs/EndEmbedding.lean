module
public import OpenTuring.SetTheory.MembershipEndEmbedding.Foundation
public import Foundation.FirstOrder.SetTheory.FunctionSet

/-! A membership end embedding transports pairs, products and set-coded functions. -/
@[expose] public section
namespace OpenTuring.SetTheory.MembershipEndEmbedding
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type u} {W : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧]
variable [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧] (j : MembershipEndEmbedding V W)
local notation "f" => j.toEmbedding

theorem map_insert (a b : V) : f (insert a b) = insert (f a) (f b) :=
  mem_ext_iff.mpr fun z => (j.image_insert_of a b (insert a b) (fun _ => mem_insert) z).trans mem_insert.symm

theorem map_singleton (a : V) : f ({a} : V) = ({f a} : W) := by
  apply mem_ext_iff.mpr
  intro z
  simp [j.mem_image_iff]

theorem map_pair (a b : V) : f ({a,b} : V) = ({f a,f b} : W) := by
  rw [j.map_insert,j.map_singleton]

variable [V↓[ℒₛₑₜ] ⊧* 𝗭] [W↓[ℒₛₑₜ] ⊧* 𝗭]

theorem map_kpair (a b : V) : f (⟨a,b⟩ₖ : V) = (⟨f a,f b⟩ₖ : W) := by
  simp only [kpair,j.map_pair,j.map_singleton]

theorem edge_iff (g a b : V) : (⟨f a,f b⟩ₖ : W) ∈ f g ↔ (⟨a,b⟩ₖ : V) ∈ g := by
  rw [← j.map_kpair,j.mem_iff]

theorem edge_origin {g A Y : V} (fn : g ∈ Y ^ A) {u v : W} (hit : (⟨u,v⟩ₖ : W) ∈ f g) :
    ∃ a ∈ A, ∃ b ∈ Y, u = f a ∧ v = f b ∧ (⟨a,b⟩ₖ : V) ∈ g := by
  obtain ⟨p,hp,equal⟩ := (j.mem_image_iff _ g).mp hit
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn p hp)
  rw [j.map_kpair] at equal
  exact ⟨a,ha,b,hb,(kpair_iff.mp equal).1,(kpair_iff.mp equal).2,hp⟩

theorem map_function {g A Y : V} (fn : g ∈ Y ^ A) : f g ∈ f Y ^ f A := by
  apply mem_function.intro
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := (j.mem_image_iff _ g).mp hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn p hp)
    rw [j.map_kpair]
    exact mem_prod_iff.mpr ⟨_,(j.mem_iff a A).mpr ha,_,(j.mem_iff b Y).mpr hb,rfl⟩
  · intro u hu
    obtain ⟨a,ha,rfl⟩ := (j.mem_image_iff _ A).mp hu
    obtain ⟨b,edge,unique⟩ := exists_unique_of_mem_function fn a ha
    refine ⟨f b,(j.edge_iff g a b).mpr edge,fun v hit => ?_⟩
    obtain ⟨a',_,b',_,first,last,entry⟩ := j.edge_origin fn hit
    exact last.trans (congrArg f (unique b' ((j.toEmbedding.injective first).symm ▸ entry)))

theorem map_product (A B : V) : f (A ×ˢ B) = f A ×ˢ f B := by
  apply mem_ext_iff.mpr
  intro z
  constructor
  · intro hz
    obtain ⟨p,hp,rfl⟩ := (j.mem_image_iff z _).mp hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod_iff.mp hp
    exact mem_prod_iff.mpr ⟨_,(j.mem_iff a A).mpr ha,_,(j.mem_iff b B).mpr hb,j.map_kpair a b⟩
  · intro hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod_iff.mp hz
    obtain ⟨u,hu,rfl⟩ := (j.mem_image_iff a A).mp ha
    obtain ⟨v,hv,rfl⟩ := (j.mem_image_iff b B).mp hb
    exact (j.map_kpair u v) ▸ (j.mem_iff _ _).mpr (kpair_mem_iff.mpr ⟨hu,hv⟩)

/-- Set-coded restrictions commute with a membership end embedding. -/
theorem map_restriction {g B D : V} (fn : g ∈ B ^ D) (i : V) : f (g ↾ i) = (SetTheory.restrict (f g) (f i)) := by
  apply mem_ext_iff.mpr
  intro p
  constructor
  · intro hp
    obtain ⟨u,hu,rfl⟩ := (j.mem_image_iff p _).mp hp
    obtain ⟨hit,a,ha,b,rfl⟩ := mem_restrict_iff.mp hu
    rw [j.map_kpair]
    exact kpair_mem_restrict_iff.mpr ⟨(j.edge_iff _ _ _).mpr hit,(j.mem_iff _ _).mpr ha⟩
  · intro hp
    obtain ⟨hit,x,hx,y,rfl⟩ := mem_restrict_iff.mp hp
    obtain ⟨u,hu,equal⟩ := (j.mem_image_iff _ g).mp hit
    obtain ⟨a,_,b,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn u hu)
    rw [j.map_kpair] at equal
    obtain ⟨rfl,rfl⟩ := kpair_inj equal
    exact (j.map_kpair a b) ▸ (j.mem_iff _ _).mpr (kpair_mem_restrict_iff.mpr ⟨hu,(j.mem_iff a i).mp hx⟩)

end OpenTuring.SetTheory.MembershipEndEmbedding
