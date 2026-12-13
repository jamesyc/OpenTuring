module
public import OpenTuring.SetTheory.GateModel.Images
public import I0_387.Source.NativeTokens
public import I0_387.Source.WellFoundedChoice

/-! Replace an ambient game position by its edges on a well-founded domain.
All replacement positions lie in one powerset, even when the original
position is outside the well-founded part. -/
@[expose] public section
namespace I0_387.Source.WellFoundedPositions
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory OpenTuring.GateModel
open I0_387Native.NativeTokens
variable {V : Type} [SetStructure V] [ZFWithoutFoundationWithTransitiveSupersets V]
local notation "W" => WFPart V
local notation "E" => (fun x y : V => x ∈ y)
local notation "EW" => (fun x y : W => x ∈ y)

noncomputable def pairSet (x y : V) := (ZFWithoutFoundationWithTransitiveSupersets.pair x y).choose

theorem mem_pairSet (x y z : V) : z ∈ pairSet x y ↔ z = x ∨ z = y :=
  (ZFWithoutFoundationWithTransitiveSupersets.pair x y).choose_spec z

instance pairSet_definable : ℒₛₑₜ-function₂[V] pairSet := by
  have spec : ℒₛₑₜ-relation₃[V] (fun p x y : V => ∀ z, z ∈ p ↔ z = x ∨ z = y) := by definability
  exact Language.Definable.of_iff spec fun v => ⟨fun h z => h.symm ▸ mem_pairSet _ _ z,
    fun h => ZFWithoutFoundationWithTransitiveSupersets.ext _ _ fun z => (h z).trans (mem_pairSet _ _ z).symm⟩

theorem pairSet_eq_doubleton (x y : W) : pairSet x.val y.val = (doubleton x y).val := by
  apply ZFWithoutFoundationWithTransitiveSupersets.ext
  intro z
  rw [mem_pairSet]
  constructor
  · rintro (rfl | rfl)
    · exact (mem_doubleton_iff (z := x)).mpr (.inl rfl)
    · exact (mem_doubleton_iff (z := y)).mpr (.inr rfl)
  · intro inside
    let t : W := ⟨z,(doubleton x y).property.mem inside⟩
    have member : t ∈ doubleton x y := inside
    exact (mem_doubleton_iff.mp member).imp (congrArg Subtype.val) (congrArg Subtype.val)

def ReadsToken (d g p : V) : Prop :=
  ∃ x ∈ d, ∃ y ∈ d, graph E d g x y ∧ p = pairSet x (pairSet (pairSet d d) y)

theorem readsToken_definable (d : V) : ℒₛₑₜ-relation (ReadsToken d) := by
  unfold ReadsToken graph
  definability

noncomputable def positionVal (d : W) (g : V) : V :=
  boundedTrace (cap d).val (readsToken_definable d.val) g

theorem positionVal_definable (d : W) : ℒₛₑₜ-function₁[V] (positionVal d) :=
  boundedTrace_definable _ (readsToken_definable d.val)

noncomputable def position (d : W) (g : V) : W :=
  ⟨positionVal d g, IsWF.of_forall_mem fun p hp => (cap d).property.mem ((mem_boundedTrace _ _ _ _).mp hp).1⟩

theorem mem_position (d : W) (g : V) (p : W) : p ∈ position d g ↔
    ∃ x ∈ d, ∃ y ∈ d, graph E d.val g x.val y.val ∧ p = edge d x y := by
  change p.val ∈ positionVal d g ↔ _
  rw [positionVal, mem_boundedTrace]
  constructor
  · rintro ⟨_,x,xd,y,yd,xy,token⟩
    let X : W := ⟨x,d.property.mem xd⟩
    let Y : W := ⟨y,d.property.mem yd⟩
    refine ⟨X,xd,Y,yd,xy,Subtype.ext ?_⟩
    simpa only [edge, ← pairSet_eq_doubleton] using token
  · rintro ⟨x,xd,y,yd,xy,rfl⟩
    refine ⟨edge_bounded d xd yd, x.val,xd,y.val,yd,xy,?_⟩
    simp only [edge, ← pairSet_eq_doubleton]

theorem graph_position (d : W) (trans : IsTransitive d) (g : V) (x y : Point d) :
    graph EW d (position d g) x.val y.val ↔ graph E d.val g x.val.val y.val.val := by
  rw [source_graph_iff d trans]
  constructor
  · rintro ⟨p,hp,token⟩
    obtain ⟨a,ad,b,bd,ab,rfl⟩ := (mem_position d g p).mp hp
    have eqs := ((I0_387Native.NativeTokens.stage d trans).edge_token (⟨a,ad⟩ : Point d) ⟨b,bd⟩ x y).mp token
    simpa only [eqs.1,eqs.2] using ab
  · intro xy
    exact ⟨edge d x.val y.val, (mem_position _ _ _).mpr ⟨x.val,x.property,y.val,y.property,xy,rfl⟩,
      ((I0_387Native.NativeTokens.stage d trans).edge_token x y x y).mpr ⟨rfl,rfl⟩⟩

theorem position_mono {d : W} {g h : V} (sub : g ⊆ h) : position d g ⊆ position d h := by
  intro p hp
  obtain ⟨x,xd,y,yd,⟨token,tg,entry⟩,eq⟩ := (mem_position d g p).mp hp
  exact (mem_position d h p).mpr ⟨x,xd,y,yd,⟨token,sub _ tg,entry⟩,eq⟩

noncomputable def layer (d : W) (s : V) : W :=
  ⟨image (positionVal_definable d) s, IsWF.of_forall_mem fun p hp => by
    obtain ⟨g,_,rfl⟩ := (mem_image _ _ _).mp hp
    exact (position d g).property⟩

theorem mem_layer (d : W) (s : V) (p : W) :
    p ∈ layer d s ↔ ∃ g ∈ s, p = position d g := by
  constructor
  · intro hp
    obtain ⟨g,hg,same⟩ := (mem_image (positionVal_definable d) s p.val).mp hp
    exact ⟨g,hg,Subtype.ext same⟩
  · rintro ⟨g,hg,rfl⟩
    exact (mem_image (positionVal_definable d) s _).mpr ⟨g,hg,rfl⟩

noncomputable def family (d : W) (K : V) : W :=
  ⟨image (image_definable (positionVal_definable d)) K, IsWF.of_forall_mem fun p hp => by
    obtain ⟨s,_,rfl⟩ := (mem_image _ _ _).mp hp
    exact (layer d s).property⟩

theorem mem_family (d : W) (K : V) (s : W) : s ∈ family d K ↔ ∃ t ∈ K, s = layer d t := by
  constructor
  · intro hs
    obtain ⟨t,ht,same⟩ := (mem_image (image_definable (positionVal_definable d)) K s.val).mp hs
    exact ⟨t,ht,Subtype.ext same⟩
  · rintro ⟨t,ht,rfl⟩
    exact (mem_image (image_definable (positionVal_definable d)) K _).mpr ⟨t,ht,rfl⟩

end I0_387.Source.WellFoundedPositions
