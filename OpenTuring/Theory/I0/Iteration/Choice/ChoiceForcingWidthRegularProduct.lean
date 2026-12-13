module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingWidthRegularBounds

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (compose_onto subset_retraction definable_ordinal_selector)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Collapse
open OpenTuring.SetTheory.Rank (cumulativeLevel)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem small_graph_misses {μ A graph : V} (big : Iteration.Inaccessible μ) (small : A ∈ cumulativeLevel μ)
    (fn : IsFunction graph) : ¬∀ y ∈ μ, ∃ x ∈ A, (⟨x,y⟩ₖ : V) ∈ graph := by
  intro covers
  let test (x y : V) := y ∈ μ ∧ (⟨x,y⟩ₖ : V) ∈ graph
  obtain ⟨F,defF,sel⟩ := definable_ordinal_selector test (by unfold test; definability)
  have picked (x : V) : F x ∈ μ := by
    rcases sel x with ok | no
    · exact ok.2.1.1
    · exact no.2 ▸ big.1.toIsTransitive.transitive _ big.2.1 _ empty_mem_ω
  have into := functionGraphOver_function A μ F defF (fun x _ => picked x)
  obtain ⟨b,hb,cap⟩ := RankGround.bound_on_small big small into
  obtain ⟨x,hx,edge⟩ := covers b hb
  have yes := (sel x).resolve_right fun no => no.1 ⟨b,big.1.of_mem hb,hb,edge⟩
  have eq : F x = b := IsFunction.unique (hf := fn) yes.2.1.2 edge
  exact mem_irrefl b (eq ▸ cap _ (mem_range_of_kpair_mem ((functionGraphOver_apply A F defF x _).mpr ⟨hx,rfl⟩)))

private theorem chart_of_bounded_segments (γ : Ordinal V) (W : V) (pop : IsNonempty W)
    (R : V → V → Prop) (dR : ℒₛₑₜ-relation[V] R) (wf : InternallyWellFounded W R)
    (linear : ∀ a ∈ W, ∀ b ∈ W, R a b ∨ a = b ∨ R b a)
    (bounds : ∀ w ∈ W, ∃ ν : Ordinal V, ν ≤ γ ∧ Iteration.Inaccessible ν.val ∧
      ∃ A ∈ cumulativeLevel ν.val, ∀ u ∈ W, R u w → u ∈ A) :
    ∃ f ∈ W ^ γ.val, range f = W := by
  obtain ⟨θ,g,c⟩ := ordinal_collapse_of_well_order W R dR wf linear
  have upper : θ ≤ γ := le_of_not_gt fun tooLarge => by
    obtain ⟨z,edge⟩ := mem_range_iff.mp (c.onto.symm ▸ (show γ.val ∈ θ.val from tooLarge))
    obtain ⟨ν,less,big,A,small,all⟩ := bounds z (mem_of_mem_functions c.function edge).1
    apply small_graph_misses big small (IsFunction.of_mem c.function)
    intro y hy
    have yγ := less y hy
    obtain ⟨w,wy⟩ := mem_range_iff.mp (c.onto.symm ▸ θ.ordinal.toIsTransitive.transitive _ tooLarge y yγ)
    exact ⟨w,all w (mem_of_mem_functions c.function wy).1 ((c.reflects _ _ _ _ wy edge).2.mpr yγ),wy⟩
  obtain ⟨e,onto⟩ := c.reverseChart
  have nonempty : IsNonempty θ.val := by
    obtain ⟨z,hz⟩ := pop
    obtain ⟨y,hy,_⟩ := exists_of_mem_function c.function z hz
    exact ⟨y,hy⟩
  obtain ⟨r,rf,rr⟩ := subset_retraction (show θ.val ⊆ γ.val from upper) nonempty
  exact ⟨compose r _,compose_function rf e,compose_onto e rr onto⟩

/-- Ordering a pair first by its largest coordinate bounds every proper
initial segment inside one of the smaller inaccessible ranks. -/
theorem limit_square_chart (γ : Ordinal V) (pos : ⊥ < γ)
    (supply : ∀ a : Ordinal V, a < γ → ∃ ν : Ordinal V, a < ν ∧ ν < γ ∧ Iteration.Inaccessible ν.val) :
    ∃ f ∈ (γ.val ×ˢ γ.val) ^ γ.val, range f = γ.val ×ˢ γ.val := by
  let W := γ.val ×ˢ γ.val
  let front (p : V) := kpair.π₁ p ∪ kpair.π₂ p
  have dFront : ℒₛₑₜ-function₁[V] front := by unfold front; definability
  let R (p q : V) := front p ∈ front q ∨ (front p = front q ∧ LexPair p q)
  have dR : ℒₛₑₜ-relation[V] R := by have := lexPair_definable (V := V); unfold R; definability
  have inG {p : V} (hp : p ∈ W) : front p ∈ γ.val := by
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod_iff.mp hp
    simp only [front,kpair.π₁_kpair,kpair.π₂_kpair]
    rcases le_total (γ.ordinal.of_mem hi).toOrdinal (γ.ordinal.of_mem hj).toOrdinal with l | r
    · have eq : i ∪ j = j := mem_ext_iff.mpr fun z => mem_union_iff.trans
        ⟨fun h => h.elim (l z) id,fun h => .inr h⟩
      exact eq.symm ▸ hj
    · have eq : i ∪ j = i := mem_ext_iff.mpr fun z => mem_union_iff.trans
        ⟨fun h => h.elim id (r z),fun h => .inl h⟩
      exact eq.symm ▸ hi
  obtain ⟨wf,lin⟩ := product_well_order γ γ W (subset_refl _)
  apply chart_of_bounded_segments γ W ⟨_,kpair_mem_iff.mpr ⟨pos,pos⟩⟩ R dR
  · intro S sub pop
    obtain ⟨t,ht⟩ := pop
    let P (a : V) := ∃ t ∈ S, front t = a
    have dP : ℒₛₑₜ-predicate[V] P := by unfold P; definability
    obtain ⟨m,⟨u,hu,um⟩,least⟩ := exists_minimal P dP ⟨(γ.ordinal.of_mem (inG (sub t ht))).toOrdinal,t,ht,rfl⟩
    let T := sep S (fun p => front p = m.val) (by definability)
    obtain ⟨v,hv,minV⟩ := wf T (fun z h => sub z (mem_sep_iff.mp h).1) ⟨u,mem_sep_iff.mpr ⟨hu,um⟩⟩
    obtain ⟨vs,vm⟩ := mem_sep_iff.mp hv
    refine ⟨v,vs,fun w hw before => ?_⟩
    rcases before with prior | ⟨same,lex⟩
    · apply not_lt_of_ge (least (γ.ordinal.of_mem (inG (sub w hw))).toOrdinal ⟨w,hw,rfl⟩)
      change front w ∈ m.val
      exact vm ▸ prior
    · exact minV w (mem_sep_iff.mpr ⟨hw,same.trans vm⟩) lex
  · intro x hx y hy
    rcases lt_trichotomy (γ.ordinal.of_mem (inG hx)).toOrdinal (γ.ordinal.of_mem (inG hy)).toOrdinal with l | eq | r
    · exact .inl (.inl l)
    · have same := congrArg Ordinal.val eq
      rcases lin x hx y hy with left | eq | right
      · exact .inl (.inr ⟨same,left⟩)
      · exact .inr (.inl eq)
      · exact .inr (.inr (.inr ⟨same.symm,right⟩))
    · exact .inr (.inr (.inl r))
  · intro w hw
    let a := (γ.ordinal.of_mem (inG hw)).toOrdinal
    obtain ⟨ν,iv,less,big⟩ := supply a (inG hw)
    have one : (1 : V) ∈ ν.val := ν.ordinal.toIsTransitive.transitive _ big.2.1 _ (by simp)
    have closed := RankForcing.regular_length_succ_closed ν one (inaccessible_regular ν big)
    have small := OpenTuring.SetTheory.Rank.ordinal_subset_level ν a.succ.val (closed a iv)
    refine ⟨ν,less.le,big,_,RankForcing.product_in_limit ν closed small small,fun p hp before => ?_⟩
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod_iff.mp hp
    have h : (γ.ordinal.of_mem (inG hp)).toOrdinal ≤ a := before.elim
      (fun lt => le_of_lt (show (γ.ordinal.of_mem (inG hp)).toOrdinal < a from lt))
      (fun eq => le_of_eq (Ordinal.ext eq.1))
    have il : (γ.ordinal.of_mem hi).toOrdinal ≤ (γ.ordinal.of_mem (inG hp)).toOrdinal := by
      intro z hz
      change z ∈ front (⟨i,j⟩ₖ : V)
      simpa only [front,kpair.π₁_kpair,kpair.π₂_kpair] using (mem_union_iff.mpr (.inl hz) : z ∈ i ∪ j)
    have jl : (γ.ordinal.of_mem hj).toOrdinal ≤ (γ.ordinal.of_mem (inG hp)).toOrdinal := by
      intro z hz
      change z ∈ front (⟨i,j⟩ₖ : V)
      simpa only [front,kpair.π₁_kpair,kpair.π₂_kpair] using (mem_union_iff.mpr (.inr hz) : z ∈ i ∪ j)
    exact kpair_mem_iff.mpr ⟨(il.trans h).trans_lt a.lt_succ,(jl.trans h).trans_lt a.lt_succ⟩

end OpenTuring.SetTheory.Forcing
