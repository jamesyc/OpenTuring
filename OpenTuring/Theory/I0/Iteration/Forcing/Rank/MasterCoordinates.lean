module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.BoundedSupports

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Choice (definable_ordinal_selector)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.RankStage

open OpenTuring.SetTheory.Graphs (pair_components_in)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono mem_cumulativeLevel)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def emptyTail (p b κ : V) : Prop := ∀ i ∈ κ, i ∉ b → value p i = ∅
private def emptyTailDef : SetTheorySemisentence 3 :=
  “p b k. ∀ i ∈ k, i ∉ b → ∃ x, !value.dfn x p i ∧ !isEmpty x”

private theorem emptyTail_defines : ℒₛₑₜ-relation₃[V] emptyTail via emptyTailDef := by
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty,SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  exact .mk fun v => by simp [emptyTailDef,emptyTail,value.defined.iff,empty.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private theorem domain_in_level {X : V} (κ : Ordinal V) (hX : X ∈ cumulativeLevel κ.val) :
    domain X ∈ cumulativeLevel κ.val := by
  obtain ⟨a,ha,bound⟩ := (mem_cumulativeLevel κ).mp hX
  refine (mem_cumulativeLevel κ).mpr ⟨a,ha,fun y hy => ?_⟩
  obtain ⟨x,hx⟩ := mem_domain_iff.mp hy
  exact (pair_components_in (OpenTuring.SetTheory.Rank.level_transitive (κ.ordinal.of_mem ha).toOrdinal) (bound _ hx)).1

private theorem image_prefix_value {j : V → V} (elem : OpenTuring.FirstOrder.MembershipFragment.Elementary (· ∈ ·) j)
    {steps cuts p b t : V} (κ : Ordinal V) (hp : p ∈ limitPoset steps cuts κ.val)
    (hb : b ∈ κ.val) (bt : t ∈ j b) :
    value (j p) t = value (j (p ↾ b)) t := by
  have fn := (mem_limit.mp hp).function
  have mapped := (SetTheoryMap.relation elem OpenTuring.SetTheory.Graphs.functionGraph_defines ![p,namePool steps κ.val,κ.val]).mp fn
  have big : IsOrdinal (j κ.val) := (SetTheoryMap.relation elem IsOrdinal.defined ![κ.val]).mp κ.ordinal
  have sub := big.toIsTransitive.transitive (j b) ((elem.mem_iff _ _).mp hb)
  have keep : j (p ↾ b) = ((j p) ↾ (j b)) := SetTheoryMap.preservesFunction elem restrict.defined ![p,b]
  rw [keep]
  exact (ClosedChoice.restricted_value mapped sub bt).symm

private theorem image_outside_bounded_prefixes {j : V → V} (elem : OpenTuring.FirstOrder.MembershipFragment.Elementary (· ∈ ·) j)
    {steps cuts p t : V} (κ : Ordinal V) (direct : κ.val ∈ cuts)
    (hp : p ∈ limitPoset steps cuts κ.val) (ht : t ∈ j κ.val)
    (outside : ∀ b ∈ κ.val, t ∉ j b) : value (j p) t = ∅ := by
  obtain ⟨b,hb,quiet⟩ := (mem_limit.mp hp).support κ.val direct κ.ordinal (subset_refl _)
  have moved : emptyTail (j p) (j b) (j κ.val) := (SetTheoryMap.relation elem emptyTail_defines ![p,b,κ.val]).mp quiet
  exact moved t ht (outside b hb)

/-- At each coordinate below j(κ), either all images are empty there, or
a single bounded stage below κ determines that coordinate for every
condition. Thus the master condition need only combine the images of
a set of prefixes of rank below κ at any one coordinate. -/
theorem direct_image_coordinate {j : V → V} (elem : OpenTuring.FirstOrder.MembershipFragment.Elementary (· ∈ ·) j)
    {steps cuts : V} (κ : Ordinal V) (direct : κ.val ∈ cuts)
    (small : ∀ i ∈ κ.val, value steps i ∈ cumulativeLevel κ.val) {t : V} (ht : t ∈ j κ.val) :
    (∀ p ∈ limitPoset steps cuts κ.val, value (j p) t = ∅) ∨
      ∃ b ∈ κ.val, ∃ A ∈ cumulativeLevel κ.val, ∀ p ∈ limitPoset steps cuts κ.val,
        p ↾ b ∈ A ∧ value (j p) t = value (j (p ↾ b)) t := by
  classical
  by_cases inside : ∃ b ∈ κ.val, t ∈ j b
  · obtain ⟨b,hb,bt⟩ := inside
    refine .inr ⟨b,hb,domain (value steps b),domain_in_level κ (small b hb),fun p hp => ?_⟩
    exact ⟨mem_domain_of_kpair_mem ((mem_limit.mp hp).legal b hb),image_prefix_value elem κ hp hb bt⟩
  · exact .inl fun p hp => image_outside_bounded_prefixes elem κ direct hp ht fun b hb bad => inside ⟨b,hb,bad⟩

/-- The restriction of the embedding coded below the height suffices
to form a ground graph of the names used by the master at a single
coordinate. The input to that graph is the bounded prefix. -/
theorem direct_image_coordinate_graph {j : V → V} (elem : OpenTuring.FirstOrder.MembershipFragment.Elementary (· ∈ ·) j)
    {steps cuts g : V} (κ height : Ordinal V) (below : κ ≤ height)
    (code : ∀ x ∈ cumulativeLevel height.val, value g x = j x)
    (direct : κ.val ∈ cuts) (small : ∀ i ∈ κ.val, value steps i ∈ cumulativeLevel κ.val)
    {t : V} (ht : t ∈ j κ.val) :
    (∀ p ∈ limitPoset steps cuts κ.val, value (j p) t = ∅) ∨
      ∃ b ∈ κ.val, ∃ A ∈ cumulativeLevel κ.val, ∃ chart : V, chart ∈ range chart ^ A ∧
        ∀ p ∈ limitPoset steps cuts κ.val, (⟨p ↾ b,value (j p) t⟩ₖ : V) ∈ chart := by
  rcases direct_image_coordinate elem κ direct small ht with empty | ⟨b,hb,A,hA,reads⟩
  · exact .inl empty
  · let out (x : V) := value (value g x) t
    have defined : ℒₛₑₜ-function₁[V] out := by unfold out; definability
    let chart := functionGraphOver A out defined
    have edge (x : V) (hx : x ∈ A) : (⟨x,out x⟩ₖ : V) ∈ chart :=
      (functionGraphOver_apply A out defined _ _).mpr ⟨hx,rfl⟩
    have fn : chart ∈ range chart ^ A :=
      functionGraphOver_function A _ out defined (fun x hx => mem_range_of_kpair_mem (edge x hx))
    refine .inr ⟨b,hb,A,hA,chart,fn,fun p hp => ?_⟩
    obtain ⟨prefixIn,same⟩ := reads p hp
    have rank : p ↾ b ∈ cumulativeLevel height.val := cumulativeLevel_mono below _
      ((OpenTuring.SetTheory.Rank.level_transitive κ).transitive _ hA _ prefixIn)
    have eq : out (p ↾ b) = value (j p) t := (congrArg (fun x : V => value x t) (code _ rank)).trans same.symm
    exact eq ▸ edge _ prefixIn

/-- At any inaccessible direct cut strictly beyond the original block,
all lifted conditions have a common ground support bound. -/
theorem direct_images_bounded_support {j : V → V} (elem : OpenTuring.FirstOrder.MembershipFragment.Elementary (· ∈ ·) j)
    {steps cuts nextSteps nextCuts g : V} (κ height c : Ordinal V) (low : κ ≤ height) (later : κ < c)
    (code : ∀ x ∈ cumulativeLevel height.val, value g x = j x)
    (direct : κ.val ∈ cuts) (targetDirect : c.val ∈ nextCuts) (big : Inaccessible c.val)
    (small : ∀ i ∈ κ.val, value steps i ∈ cumulativeLevel κ.val)
    (fits : c.val ⊆ j κ.val)
    (moves : ∀ p ∈ limitPoset steps cuts κ.val, j p ∈ limitPoset nextSteps nextCuts (j κ.val)) :
    ∃ d ∈ c.val, ∀ p ∈ limitPoset steps cuts κ.val, ∀ t ∈ c.val, t ∉ d → value (j p) t = ∅ := by
  classical
  by_cases covered : ∃ b ∈ κ.val, c.val ⊆ j b
  · obtain ⟨b,hb,bc⟩ := covered
    let A := domain (value steps b)
    have little : A ∈ cumulativeLevel κ.val := domain_in_level κ (small b hb)
    let test (x d : V) := d ∈ c.val ∧ emptyTail (value g x) d c.val
    have defined : ℒₛₑₜ-relation[V] test := by
      have dTail : ℒₛₑₜ-relation₃[V] emptyTail := emptyTail_defines.to_definable
      unfold test
      definability
    obtain ⟨F,df,choose⟩ := definable_ordinal_selector test defined
    have inside (x : V) : F x ∈ c.val := by
      rcases choose x with yes | no
      · exact yes.2.1.1
      · exact no.2 ▸ c.ordinal.toIsTransitive.transitive _ big.2.1 _ empty_mem_ω
    have chart : functionGraphOver A F df ∈ c.val ^ A :=
      functionGraphOver_function _ _ _ _ fun x _ => inside x
    obtain ⟨d,hd,cap⟩ := RankGround.bound_on_small big (cumulativeLevel_mono later.le _ little) chart
    refine ⟨d,hd,fun p hp t ht beyond => ?_⟩
    let x := p ↾ b
    have xA : x ∈ A := mem_domain_of_kpair_mem ((mem_limit.mp hp).legal b hb)
    have xRank : x ∈ cumulativeLevel height.val := cumulativeLevel_mono low _
      ((OpenTuring.SetTheory.Rank.level_transitive κ).transitive _ little _ xA)
    have agrees (u : V) (hu : u ∈ c.val) : value (j p) u = value (value g x) u :=
      (image_prefix_value elem κ hp hb (bc u hu)).trans (congrArg (fun y : V => value y u) (code _ xRank).symm)
    obtain ⟨bound,ok,quiet⟩ := (mem_limit.mp (moves p hp)).support c.val targetDirect c.ordinal fits
    have picked := (choose x).resolve_right fun no =>
      no.1 ⟨bound,c.ordinal.of_mem ok,ok,fun u hu late => (agrees u hu).symm.trans (quiet u hu late)⟩
    have smaller : F x ∈ d := cap _ (mem_range_of_kpair_mem
      ((functionGraphOver_apply A F df x (F x)).mpr ⟨xA,rfl⟩))
    exact (agrees t ht).trans (picked.2.1.2 t ht fun h =>
      beyond ((c.ordinal.of_mem hd).toIsTransitive.transitive _ smaller _ h))
  · let image (x : V) := value g x
    have defined : ℒₛₑₜ-function₁[V] image := by unfold image; definability
    have reads (x : V) (hx : x ∈ κ.val) : image x = j x :=
      code x (cumulativeLevel_mono low x (OpenTuring.SetTheory.Rank.ordinal_subset_level κ x hx))
    have below (x : V) (hx : x ∈ κ.val) : image x ∈ c.val := by
      have ord : IsOrdinal (j x) := (SetTheoryMap.relation elem IsOrdinal.defined ![x]).mp (κ.ordinal.of_mem hx)
      have less : ord.toOrdinal < c := lt_of_not_ge fun alt => covered ⟨x,hx,alt⟩
      rw [reads x hx]
      exact less
    have chart : functionGraphOver κ.val image defined ∈ c.val ^ κ.val :=
      functionGraphOver_function _ _ _ _ below
    obtain ⟨d,hd,cap⟩ := inaccessible_regular c big κ.val later _ chart
    refine ⟨d,hd,fun p hp t ht beyond => image_outside_bounded_prefixes elem κ direct hp (fits t ht) ?_⟩
    intro x hx hit
    have small : image x ∈ d := cap _ (mem_range_of_kpair_mem
      ((functionGraphOver_apply κ.val image defined x (image x)).mpr ⟨hx,rfl⟩))
    have tSmall : t ∈ image x := (reads x hx).symm ▸ hit
    exact beyond ((c.ordinal.of_mem hd).toIsTransitive.transitive _ small _ tSmall)

end OpenTuring.SetTheory.Forcing.Iteration
