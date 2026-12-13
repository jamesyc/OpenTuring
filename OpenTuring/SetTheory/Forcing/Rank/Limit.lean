module
public import OpenTuring.SetTheory.Forcing.Rank.ClosedChoiceHistories
public import OpenTuring.SetTheory.Forcing.Rank.Successor

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.SetTheory
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Each successor stage reads the condition as a prefix and a name. -/
@[expose] noncomputable def coordinate (p i : V) : V := (⟨p ↾ i,value p i⟩ₖ : V)

/-- At a direct limit the nonempty coordinates are bounded. The set of
cuts also records earlier direct limits inside an inverse-limit thread. -/
@[expose] def Support (cuts height p : V) : Prop :=
  ∀ α ∈ cuts, IsOrdinal α → α ⊆ height → ∃ b ∈ α, ∀ i ∈ α, i ∉ b → value p i = ∅

noncomputable def namePool (steps height : V) : V :=
  ⋃ˢ (repl (fun i => range (value steps i)) (by definability) height)

theorem mem_namePool_iff {steps height x : V} :
    x ∈ namePool steps height ↔ ∃ i ∈ height, x ∈ range (value steps i) := by
  unfold namePool
  constructor
  · intro hx
    obtain ⟨r,hr,inside⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i,hi,rfl⟩ := (repl_spec _).mp hr
    exact ⟨i,hi,inside⟩
  · rintro ⟨i,hi,inside⟩
    exact mem_sUnion_iff.mpr ⟨_,(repl_spec _).mpr ⟨i,hi,rfl⟩,inside⟩

private theorem pool_mem {steps height i p x : V} (hi : i ∈ height) (step : (⟨p,x⟩ₖ : V) ∈ value steps i) :
    x ∈ namePool steps height := mem_namePool_iff.mpr ⟨i,hi,mem_range_of_kpair_mem step⟩

structure Thread (steps cuts height p : V) : Prop where
  fn : IsFunction p
  length : domain p = height
  legal : ∀ i ∈ height, coordinate p i ∈ value steps i
  support : Support cuts height p

noncomputable def limitPoset (steps cuts height : V) : V :=
  sep (namePool steps height ^ height) (fun p : V =>
    (∀ i ∈ height, coordinate p i ∈ value steps i) ∧ Support cuts height p) (by unfold coordinate Support; definability)

theorem Thread.function {steps cuts height p : V} (h : Thread steps cuts height p) :
    p ∈ namePool steps height ^ height := by
  letI := h.fn
  have sub : range p ⊆ namePool steps height := by
    intro x hx
    obtain ⟨i,edge⟩ := mem_range_iff.mp hx
    have hi : i ∈ height := h.length ▸ mem_domain_of_kpair_mem edge
    exact value_of_entry edge ▸ pool_mem hi (h.legal i hi)
  have into := mem_function_of_mem_function_of_subset (IsFunction.mem_function p) sub
  exact h.length ▸ into

theorem mem_limit {steps cuts height p : V} : p ∈ limitPoset steps cuts height ↔ Thread steps cuts height p := by
  change _ ∈ sep _ _ _ ↔ _
  rw [mem_sep_iff]
  exact ⟨fun h => ⟨IsFunction.of_mem h.1,domain_eq_of_mem_function h.1,h.2.1,h.2.2⟩,
    fun h => ⟨h.function,h.legal,h.support⟩⟩

variable {steps cuts height : V}

theorem coordinate_restrict {p a i X : V} (fn : p ∈ X ^ height) (sub : a ⊆ height)
    (ord : IsOrdinal a) (hi : i ∈ a) : coordinate (p ↾ a) i = coordinate p i := by
  unfold coordinate
  rw [restrict_restrict_of_subset (ord.toIsTransitive.transitive _ hi),ClosedChoice.restricted_value fn sub hi]

theorem Support.restrict {p a X : V} (h : Support cuts height p) (fn : p ∈ X ^ height) (sub : a ⊆ height) :
    Support cuts a (p ↾ a) := by
  intro α atCut ordCut small
  obtain ⟨b,hb,tail⟩ := h α atCut ordCut (subset_trans small sub)
  exact ⟨b,hb,fun i hi late => (ClosedChoice.restricted_value fn sub (small i hi)).trans (tail i hi late)⟩

theorem Thread.restrict {p a : V} (h : Thread steps cuts height p) (sub : a ⊆ height) (ord : IsOrdinal a) :
    Thread steps cuts a (p ↾ a) := by
  have typed := ClosedChoice.restriction_fn h.function sub
  refine ⟨IsFunction.of_mem typed,domain_eq_of_mem_function typed,fun i hi => ?_,h.support.restrict h.function sub⟩
  rw [coordinate_restrict h.function sub ord hi]
  exact h.legal i (sub i hi)

/-- Compare threads in every successor order below the limit. -/
noncomputable def limitOrder (steps orders cuts height : V) : V :=
  let P := limitPoset steps cuts height
  boundedRelationGraph P P (fun p q : V => ∀ i ∈ height, Refines (value orders i) (coordinate p i) (coordinate q i))
    (by unfold coordinate Refines; definability)

theorem mem_limitOrder {orders e : V} : e ∈ limitOrder steps orders cuts height ↔
    ∃ p ∈ limitPoset steps cuts height, ∃ q ∈ limitPoset steps cuts height, e = (⟨p,q⟩ₖ : V) ∧
      ∀ i ∈ height, Refines (value orders i) (coordinate p i) (coordinate q i) := by
  unfold limitOrder
  exact mem_bounded_graph_iff

theorem limitOrder_reads {orders p q : V} (hp : Thread steps cuts height p) (hq : Thread steps cuts height q) :
    Refines (limitOrder steps orders cuts height) p q ↔
      ∀ i ∈ height, Refines (value orders i) (coordinate p i) (coordinate q i) := by
  change (⟨p,q⟩ₖ : V) ∈ limitOrder steps orders cuts height ↔ _
  unfold limitOrder
  rw [boundedRelationGraph_reads]
  simp only [mem_limit,hp,hq,true_and]

/-- Reflexivity and transitivity pass to a limit coordinatewise. -/
theorem limit_laws {orders : V}
    (refl : ∀ i ∈ height, ∀ u ∈ value steps i, Refines (value orders i) u u)
    (trans : ∀ i ∈ height, ∀ a ∈ value steps i, ∀ b ∈ value steps i, ∀ c ∈ value steps i,
      Refines (value orders i) a b → Refines (value orders i) b c → Refines (value orders i) a c) :
    let P := limitPoset steps cuts height
    let R := limitOrder steps orders cuts height
    (∀ p ∈ P, Refines R p p) ∧ (∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, Refines R a b → Refines R b c → Refines R a c) := by
  constructor
  · intro p hp
    have tp := mem_limit.mp hp
    exact (limitOrder_reads tp tp).mpr fun i hi => refl i hi _ (tp.legal i hi)
  · intro a ha b hb c hc ab bc
    have ta := mem_limit.mp ha
    have tb := mem_limit.mp hb
    have tc := mem_limit.mp hc
    exact (limitOrder_reads ta tc).mpr fun i hi => trans i hi _ (ta.legal i hi) _ (tb.legal i hi) _ (tc.legal i hi)
      ((limitOrder_reads ta tb).mp ab i hi) ((limitOrder_reads tb tc).mp bc i hi)

/-- Restriction is a ground set function and preserves the order, for
every initial ordinal and for both choices of support at the full limit. -/
private theorem restrict_points_definable : ℒₛₑₜ-function₂[V] (fun a p : V => p ↾ a) := by
  definability

/-- The actual set graph of restriction to an earlier ordinal. -/
noncomputable def restrictionGraph (P a : V) : V :=
  parameterGraph (fun d p : V => p ↾ d) restrict_points_definable P a

theorem restrictionGraph_definable : ℒₛₑₜ-function₂[V] (restrictionGraph : V → V → V) :=
  parameterGraph_definable _ restrict_points_definable

theorem restrictionGraph_reads {P a p : V} (hp : p ∈ P) :
    value (restrictionGraph P a) p = p ↾ a := by
  have fn := parameterGraph_function (fun d q : V => q ↾ d) restrict_points_definable P
    (range (restrictionGraph P a)) a (fun i hi =>
      mem_range_of_kpair_mem ((parameterGraph_apply _ _ _ _ _ _).mpr ⟨hi,rfl⟩))
  letI : IsFunction (restrictionGraph P a) := IsFunction.of_mem fn
  exact value_of_entry ((parameterGraph_apply _ _ _ _ _ _).mpr ⟨hp,rfl⟩)

theorem restrictionGraph_function {steps cuts : V} {a height : Ordinal V} (le : a ≤ height) :
    restrictionGraph (limitPoset steps cuts height.val) a.val ∈
      limitPoset steps cuts a.val ^ limitPoset steps cuts height.val :=
  parameterGraph_function _ _ _ _ _ fun _ hp => mem_limit.mpr ((mem_limit.mp hp).restrict le a.ordinal)

theorem restrictionGraph_mono {steps orders cuts : V} {a height : Ordinal V} (le : a ≤ height)
    {p q : V} (hp : p ∈ limitPoset steps cuts height.val) (hq : q ∈ limitPoset steps cuts height.val)
    (pq : Refines (limitOrder steps orders cuts height.val) p q) :
    Refines (limitOrder steps orders cuts a.val) (value (restrictionGraph (limitPoset steps cuts height.val) a.val) p)
      (value (restrictionGraph (limitPoset steps cuts height.val) a.val) q) := by
  rw [restrictionGraph_reads hp,restrictionGraph_reads hq]
  have h := mem_limit.mp hp
  have k := mem_limit.mp hq
  apply (limitOrder_reads (h.restrict le a.ordinal) (k.restrict le a.ordinal)).mpr
  intro i hi
  rw [coordinate_restrict h.function le a.ordinal hi,coordinate_restrict k.function le a.ordinal hi]
  exact (limitOrder_reads h k).mp pq i (le i hi)

theorem restriction_map (steps orders cuts : V) {a height : Ordinal V} (le : a ≤ height) :
    ∃ π ∈ limitPoset steps cuts a.val ^ limitPoset steps cuts height.val,
      (∀ p ∈ limitPoset steps cuts height.val, value π p = p ↾ a.val) ∧
      ∀ p ∈ limitPoset steps cuts height.val, ∀ q ∈ limitPoset steps cuts height.val,
        Refines (limitOrder steps orders cuts height.val) p q →
        Refines (limitOrder steps orders cuts a.val) (value π p) (value π q) :=
  ⟨restrictionGraph (limitPoset steps cuts height.val) a.val,restrictionGraph_function le,
    fun _ hp => restrictionGraph_reads hp,fun _ hp _ hq pq => restrictionGraph_mono le hp hq pq⟩

end OpenTuring.SetTheory.Forcing.Iteration
