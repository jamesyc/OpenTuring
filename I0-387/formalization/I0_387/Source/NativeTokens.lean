module
public import OpenTuring.SetTheory.PairHull
public import OpenTuring.SetTheory.Graphs.FoundationSyntax
public import OpenTuring.SetTheory.Graphs.TokenCodes
public import I0_387.Source.Sentences

@[expose] public section

/-! A native set of directed graph tokens. Its closure uses the model's
internal pair hull; no externally finite tree enumeration is used. -/
namespace I0_387Native.NativeTokens
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory OpenTuring.SetTheory.Graphs I0_387.Source
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun x y : V => x∈y)
abbrev Point (d : V) := {x : V // x∈d}

noncomputable def stage (d : V) (trans : IsTransitive d) : TokenStage V where
  mem := E
  domain := d
  transitive {x y} xy yd := trans.transitive y yd x xy
  external := mem_irrefl d
  pair := doubleton
  mem_pair := mem_doubleton_iff

noncomputable def edge (d x y : V) : V := doubleton x (doubleton (doubleton d d) y)
instance edge_definable : ℒₛₑₜ-function₃[V] edge := by unfold edge; definability

noncomputable def base (d : V) : V := d ∪ ℘ (insert (doubleton d d) d)
noncomputable def cap (d : V) : V := ℘ (base d)
theorem edge_bounded (d : V) {x y : V} (hx : x∈d) (hy : y∈d) : edge d x y∈cap d := by
  have tag : doubleton (doubleton d d) y∈℘ (insert (doubleton d d) d) := by
    rw [mem_power_iff]
    intro z hz
    rcases mem_doubleton_iff.mp hz with rfl|rfl <;> simp [hy]
  change edge d x y∈℘ (base d)
  rw [mem_power_iff]
  intro z hz
  rcases mem_doubleton_iff.mp hz with rfl|rfl
  · exact mem_union_iff.mpr (.inl hx)
  · exact mem_union_iff.mpr (.inr tag)

noncomputable def seeds (d g : V) : V :=
  {p∈cap d; ∃ x∈d, ∃ y∈d, ⟨x, y⟩ₖ ∈ g ∧ p=edge d x y}
theorem mem_seeds (d g p : V) : p∈seeds d g ↔ ∃ x∈d, ∃ y∈d, ⟨x, y⟩ₖ ∈ g ∧ p=edge d x y := by
  rw [seeds,mem_sep_iff]
  apply and_iff_right_of_imp
  rintro ⟨x,hx,y,hy,_,same⟩
  exact same.symm ▸ edge_bounded d hx hy
noncomputable def hull (d g : V) : V := PairHull.hull (seeds d g)

theorem outside (d g : V) (trans : IsTransitive d) : ∀ p∈hull d g, p∉d := by
  apply PairHull.induction (seeds d g) (fun p => p∉d) (by definability)
  · intro p hp
    obtain ⟨x,hx,y,hy,_,rfl⟩ := (mem_seeds d g p).mp hp
    let S := stage d trans
    let X : S.Elem := ⟨x,hx⟩
    let Y : S.Elem := ⟨y,hy⟩
    exact (TokenStage.Generated.seed (S := S) (j := fun _ => Y) X).outside
  · intro a _ b _ ha _ h
    exact ha (trans.transitive _ h a (mem_doubleton_iff.mpr (.inl rfl)))

theorem asToken (d g : V) (trans : IsTransitive d) (f : Point d → Point d)
    (graph : ∀ x y, ⟨x.val, y.val⟩ₖ ∈ g ↔ y=f x) {p : V} (hp : p∈hull d g) :
    ∃ a : Option (Point d), ∀ x y, (stage d trans).token p x y ↔ a=some x ∧ y=f x := by
  rcases (PairHull.unfold_hull (seeds d g) p).mp hp with seed|⟨a,ha,b,hb,rfl⟩
  · obtain ⟨x,hx,y,hy,xy,rfl⟩ := (mem_seeds d g p).mp seed
    let X : Point d := ⟨x,hx⟩
    let Y : Point d := ⟨y,hy⟩
    have same : Y=f X := (graph X Y).mp xy
    have eq : edge d x y=(stage d trans).edge X (f X) :=
      congrArg (fun z : Point d => (stage d trans).edge X z) same
    rw [eq]
    exact (TokenStage.Generated.seed (S := stage d trans) (j := f) X).asToken
  · refine ⟨none,fun x y => ⟨?_,fun h => nomatch h.1⟩⟩
    rintro ⟨member,rest⟩
    rcases mem_doubleton_iff.mp member with eq|eq
    · exact False.elim (outside d g trans a ha (eq ▸ x.property))
    · exact False.elim (outside d g trans b hb (eq ▸ x.property))

theorem asPosition (d g : V) (trans : IsTransitive d) (f : Point d → Point d)
    (graph : ∀ x y, ⟨x.val, y.val⟩ₖ ∈ g ↔ y=f x) {p : V} (hp : p∈hull d g) :
    ∃ a b : Option (Point d), ∀ x y, (stage d trans).position p x y ↔
      (a=some x ∨ b=some x) ∧ y=f x := by
  rcases (PairHull.unfold_hull (seeds d g) p).mp hp with seed|⟨a,ha,b,hb,rfl⟩
  · obtain ⟨x,hx,y,hy,_,rfl⟩ := (mem_seeds d g p).mp seed
    refine ⟨none,none,fun u v => ?_⟩
    have inert := (stage d trans).edge_inert ⟨x,hx⟩ ⟨y,hy⟩ u v
    exact iff_of_false inert (by simp)
  · obtain ⟨x,hx⟩ := asToken d g trans f graph ha
    obtain ⟨y,hy⟩ := asToken d g trans f graph hb
    refine ⟨x,y,fun u v => ?_⟩
    change (∃ t, t∈doubleton a b ∧ (stage d trans).token t u v) ↔ _
    simp only [mem_doubleton_iff,exists_or,or_and_right]
    simp [hx,hy]

theorem source_graph_iff (d : V) (trans : IsTransitive d) (p : V) (x y : Point d) :
    graph E d p x.val y.val ↔ (stage d trans).position p x y := by
  exact ⟨fun ⟨t,ht,hx,u,hu,hy,out⟩ => ⟨t,ht,hx,u,hu,out,hy⟩,
    fun ⟨t,ht,hx,u,hu,out,hy⟩ => ⟨t,ht,hx,u,hu,hy,out⟩⟩

theorem hull_graph (d g : V) (trans : IsTransitive d) (f : Point d → Point d)
    (graph : ∀ x y, ⟨x.val, y.val⟩ₖ ∈ g ↔ y=f x) (x y : Point d) :
    I0_387.Source.graph E d (hull d g) x.val y.val ↔ y=f x := by
  rw [source_graph_iff d trans]
  constructor
  · rintro ⟨p,hp,token⟩
    obtain ⟨a,read⟩ := asToken d g trans f graph hp
    exact ((read x y).mp token).2
  · intro same
    have member : edge d x.val y.val∈hull d g := PairHull.subset_hull _ _
      ((mem_seeds d g _).mpr ⟨x.val,x.property,y.val,y.property,(graph x y).mpr same,rfl⟩)
    exact ⟨_,member,((stage d trans).edge_token x y x y).mpr ⟨rfl,rfl⟩⟩

theorem directed (d g : V) : upper E (hull d g) := by
  intro p hp q hq
  exact ⟨doubleton p q,PairHull.pair_mem hp hq,mem_doubleton_iff.mpr (.inl rfl),mem_doubleton_iff.mpr (.inr rfl)⟩

noncomputable def bound (d g : V) : V := (hull d g ∪ cap d) ∪ base d
noncomputable def arena (d g : V) : V := ℘ (bound d g)
theorem hull_in_arena (d g : V) : hull d g⊆arena d g := by
  intro p hp
  rw [arena,mem_power_iff]
  rcases (PairHull.unfold_hull (seeds d g) p).mp hp with seed|⟨a,ha,b,hb,rfl⟩
  · have small : p∈cap d := by
      obtain ⟨x,hx,y,hy,_,same⟩ := (mem_seeds d g p).mp seed
      exact same.symm ▸ edge_bounded d hx hy
    exact fun z hz => mem_union_iff.mpr (.inr (mem_power_iff.mp small z hz))
  · intro z hz
    exact mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl ((mem_doubleton_iff.mp hz).elim (· ▸ ha) (· ▸ hb)))))

theorem extend_in_arena {d g p edges : V} (old : p∈arena d g) (new : edges⊆cap d) : p∪edges∈arena d g := by
  apply mem_power_iff.mpr
  intro z hz
  rcases mem_union_iff.mp hz with hz|hz
  · exact mem_power_iff.mp old z hz
  · exact mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr (new z hz))))

end I0_387Native.NativeTokens
