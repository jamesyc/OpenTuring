module
public import I0_387.Source.WellFoundedPositions
public import I0_387.Source.NativeRankForward

/-! Project each game layer into the well-founded part while retaining all
edges on its domain and both responses to every challenge. -/
@[expose] public section
namespace I0_387.Source.WellFoundedPositions
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory OpenTuring.GateModel
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Classes.InternalGame OpenTuring.SetTheory.Choice OpenTuring.SetTheory.Rank
open I0_387Native.NativeTokens (Point)
variable {V : Type} [SetStructure V] [ZFWithoutFoundationWithTransitiveSupersets V]
local notation "W" => WFPart V
local notation "E" => (fun x y : V => x ∈ y)
local notation "EW" => (fun x y : W => x ∈ y)

private theorem position_reads {d x y : W} (tr : IsTransitive d) (g : V)
    (xd : x ∈ d) (yd : y ∈ d) :
    graph EW d (position d g) x y ↔ graph E d.val g x.val y.val :=
  graph_position d tr g ⟨x,xd⟩ ⟨y,yd⟩

theorem atomic_family {d : W} (tr : IsTransitive d) {K : V} (source : atomic E d.val K) :
    atomic EW d (family d K) := by
  obtain ⟨s,sk,valid⟩ := source
  refine ⟨layer d s,(mem_family d K _).mpr ⟨s,sk,rfl⟩,?_⟩
  intro p hp x xd y yd z zd w wd xy zw
  obtain ⟨g,gs,rfl⟩ := (mem_layer d s p).mp hp
  exact valid g gs x.val xd y.val yd z.val zd w.val wd
    ((position_reads tr _ xd yd).mp xy) ((position_reads tr _ zd wd).mp zw)

theorem predecessor_family {d : W} (tr : IsTransitive d) {j K : V}
    (source : predecessor E d.val j K) : predecessor EW d (layer d j) (family d K) := by
  intro t ht
  obtain ⟨next,nK,rfl⟩ := (mem_family d K t).mp ht
  obtain ⟨prior,pK,initial,answers⟩ := source next nK
  refine ⟨layer d prior,(mem_family d K _).mpr ⟨prior,pK,rfl⟩,?_,?_⟩
  · intro p hp
    obtain ⟨g,gj,rfl⟩ := (mem_layer d j p).mp hp
    exact (mem_layer d prior _).mpr ⟨g,initial g gj,rfl⟩
  · intro p hp x xd
    obtain ⟨g,gPrior,rfl⟩ := (mem_layer d prior p).mp hp
    obtain ⟨h,hNext,sub,⟨a,ad,ax⟩,b,bd,xb⟩ := answers g gPrior x.val xd
    let A : W := ⟨a,d.property.mem ad⟩
    let B : W := ⟨b,d.property.mem bd⟩
    exact ⟨position d h,(mem_layer d next _).mpr ⟨h,hNext,rfl⟩,position_mono sub,
      ⟨A,ad,(position_reads tr h (x := A) ad xd).mpr ax⟩,
      B,bd,(position_reads tr h (y := B) xd bd).mpr xb⟩

private def Token (j : V) := {p : V // p ∈ j}

private def Entry (d : W) {j : V} (p : Token j) (x y : W) : Prop :=
  x ∈ d ∧ y ∈ d ∧ x.val ∈ p.val ∧ ∃ u ∈ p.val, y.val ∈ u ∧ u ∉ d.val

private theorem token_cover (d : W) (tr : IsTransitive d) {j : V} (dir : upper E j)
    (a b : Token j) : ∃ p ∈ layer d j,
    (∀ x y, Entry d a x y → graph EW d p x y) ∧ (∀ x y, Entry d b x y → graph EW d p x y) := by
  obtain ⟨q,qj,aq,bq⟩ := dir a.val a.property b.val b.property
  exact ⟨position d q,(mem_layer d j _).mpr ⟨q,qj,rfl⟩,
    fun _ _ ⟨xd,yd,read⟩ => (position_reads tr q xd yd).mpr ⟨a.val,aq,read⟩,
    fun _ _ ⟨xd,yd,read⟩ => (position_reads tr q xd yd).mpr ⟨b.val,bq,read⟩⟩

private theorem projected_graph {d : W} (tr : IsTransitive d) {j : V}
    (layers : GameLayers (positionReading d) d (layer d j)) (dir : upper E j) (totalG : total E d.val j) :
    ∃ g : W, g ∈ d ^ d ∧ ∀ x y : W, ⟨x,y⟩ₖ ∈ g ↔ x ∈ d ∧ y ∈ d ∧ graph E d.val j x.val y.val := by
  obtain ⟨g,subset,actual⟩ := graph_object d (position d j)
  have entries (x y : W) : ⟨x,y⟩ₖ ∈ g ↔ x ∈ d ∧ y ∈ d ∧ graph E d.val j x.val y.val := by
    rw [actual]
    exact ⟨fun ⟨xd,yd,e⟩ => ⟨xd, yd,(position_reads tr j xd yd).mp e⟩,
      fun ⟨xd,yd,e⟩ => ⟨xd,yd,(position_reads tr j xd yd).mpr e⟩⟩
  refine ⟨g,mem_function_iff.mpr ⟨subset,?_⟩,entries⟩
  intro x xd
  obtain ⟨y,yd,edge⟩ := totalG x.val xd
  let Y : W := ⟨y,d.property.mem yd⟩
  refine ⟨Y,(entries x Y).mpr ⟨xd,yd,edge⟩,?_⟩
  intro z hz
  obtain ⟨_,zd,c,cj,readC⟩ := (entries x z).mp hz
  obtain ⟨b,bj,readB⟩ := edge
  obtain ⟨p,pseed,first,second⟩ := token_cover d tr dir ⟨c,cj⟩ ⟨b,bj⟩
  have pNext := (layers.plays 0 zero_mem_ω).1 p pseed
  exact (equality_agrees tr layers.atom ((layers.plays 0 zero_mem_ω).2 p pNext)
    xd zd xd (show Y ∈ d from yd) (first x z ⟨xd,zd,readC⟩) (second x Y ⟨xd,yd,readB⟩)).mp rfl

/-- The ambient token sets may be ill-founded. Their traces on the well-founded
stage form the same predecessor game there, with a set-coded elementary graph. -/
theorem wf_rank (irrefl : ∀ x : V, x ∉ x) (dc : PointedDC W) (raw : rankSpec E true) :
    W↓[ℒₛₑₜ] ⊧ rankEmbeddingSentence := by
  obtain ⟨d,j,K,t,st,atom,pred,initial,totalG,dir,move⟩ := raw
  change t = j at initial
  subst t
  obtain ⟨D,rfl,stageD⟩ := wf_stage irrefl st
  have tr := stage_transitive stageD
  obtain ⟨layers⟩ := nativeGameLayers dc (atomic_family tr atom) (predecessor_family tr pred)
  obtain ⟨g,fn,entries⟩ := projected_graph tr layers dir totalG
  obtain ⟨x,xd,moved,large⟩ := move
  let X : W := ⟨x,D.property.mem xd⟩
  obtain ⟨_,_,fallback,stored,_⟩ := totalG x xd
  have binary : BinaryPreservation D g := by
    intro word formed i inside arity a b lhs rhs mapped
    apply layers.preserves_binary_of_tokens tr ⟨X,xd⟩ (⟨fallback,stored⟩ : Token j)
      (Entry D) _ (token_cover D tr dir) formed inside arity lhs rhs mapped
    intro x y read
    obtain ⟨xD,yD,t,tj,entry⟩ := (entries x y).mp read
    exact ⟨⟨t,tj⟩,xD,yD,entry⟩
  have highX : high EW D X := fun a ad b ba z zb => large a.val ad b.val ba z.val zb
  have moves : ⟨X,X⟩ₖ ∉ g := fun fixed => moved ((entries X X).mp fixed).2.2
  obtain ⟨γ,same⟩ := rank_height_of_preservesLargest ((stage_iff_cumulativeLevel D).mp stageD)
    fn (preservesLargest_of_binary binary) (p := X) xd moves highX
  exact rank_embedding_of_binary γ (same ▸ fn) (same ▸ binary) (same ▸ xd : X ∈ _) moves

end I0_387.Source.WellFoundedPositions
