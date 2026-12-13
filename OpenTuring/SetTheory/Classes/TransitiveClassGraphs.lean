module
public import OpenTuring.SetTheory.Classes.TransitiveClass
public import OpenTuring.SetTheory.Graphs.EndEmbedding

/-! The membership end embedding and absolute graph operations of a transitive class. -/
@[expose] public section
namespace OpenTuring.SetTheory.Classes.TransitiveClass

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => Subtype P

def inclusion : MembershipEndEmbedding Point V where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  mem_image z a := ⟨fun h => ⟨⟨z, TransitiveClass.mem a.property h⟩, h, rfl⟩,
    fun ⟨_, h, eq⟩ => eq.symm ▸ h⟩

theorem entry_iff (g a b : Point) : (⟨a,b⟩ₖ : Point) ∈ g ↔ (⟨a.val,b.val⟩ₖ : V) ∈ g.val :=
  (inclusion.edge_iff g a b).symm

omit [Nonempty Point] in
omit [Point↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem pair_components (f : Point) {a b : V} (edge : (⟨a,b⟩ₖ : V) ∈ f.val) :
    P a ∧ P b := by
  have pair := TransitiveClass.mem f.property edge
  have inner := TransitiveClass.mem pair (show ({a,b} : V) ∈ (⟨a,b⟩ₖ : V) by simp [kpair])
  exact ⟨TransitiveClass.mem inner (by simp), TransitiveClass.mem inner (by simp)⟩

theorem range_val (f : Point) : (range f).val = range f.val := by
  apply mem_ext_iff.mpr
  intro z
  constructor
  · intro hz
    let y : Point := ⟨z, TransitiveClass.mem (range f).property hz⟩
    obtain ⟨x, entry⟩ := mem_range_iff.mp (show y ∈ range f from hz)
    exact mem_range_iff.mpr ⟨x.val, (entry_iff f x y).mp entry⟩
  · intro hz
    obtain ⟨x, entry⟩ := mem_range_iff.mp hz
    obtain ⟨p,q⟩ := pair_components f entry
    exact (show (⟨z,q⟩ : Point) ∈ range f from
      mem_range_iff.mpr ⟨⟨x,p⟩, (entry_iff f ⟨x,p⟩ ⟨z,q⟩).mpr entry⟩)

theorem function_iff (f A B : Point) : f ∈ B ^ A ↔ f.val ∈ B.val ^ A.val := by
  constructor
  · intro good
    apply mem_function.intro
    · intro p hp
      let q : Point := ⟨p, TransitiveClass.mem f.property hp⟩
      obtain ⟨a, ha, b, hb, eq⟩ := mem_prod_iff.mp (subset_prod_of_mem_function good q hp)
      exact mem_prod_iff.mpr ⟨a.val, ha, b.val, hb, (congrArg (fun x : Point => x.val) eq).trans (inclusion.map_kpair a b)⟩
    · intro x hx
      let a : Point := ⟨x, TransitiveClass.mem A.property hx⟩
      obtain ⟨b, edge, unique⟩ := exists_unique_of_mem_function good a hx
      refine ⟨b.val, (entry_iff f a b).mp edge, fun y hy => ?_⟩
      let c : Point := ⟨y, (pair_components f hy).2⟩
      exact congrArg (fun x : Point => x.val) (unique c ((entry_iff f a c).mpr hy))
  · intro good
    apply mem_function.intro
    · intro p hp
      obtain ⟨x, hx, y, hy, eq⟩ := mem_prod_iff.mp (subset_prod_of_mem_function good p.val hp)
      let a : Point := ⟨x, TransitiveClass.mem A.property hx⟩
      let b : Point := ⟨y, TransitiveClass.mem B.property hy⟩
      exact mem_prod_iff.mpr ⟨a, hx, b, hy, Subtype.ext (eq.trans (inclusion.map_kpair a b).symm)⟩
    · intro a ha
      obtain ⟨y, hy, unique⟩ := exists_unique_of_mem_function good a.val ha
      let b : Point := ⟨y, (pair_components f hy).2⟩
      exact ⟨b, (entry_iff f a b).mpr hy, fun c hc =>
        Subtype.ext (unique c.val ((entry_iff f a c).mp hc))⟩

end OpenTuring.SetTheory.Classes.TransitiveClass
