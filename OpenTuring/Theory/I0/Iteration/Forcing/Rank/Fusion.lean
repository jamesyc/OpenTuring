module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.IterationModel
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.UnionName

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (definable_ordinal_selector)
open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.OrdinalChoice
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem entry_def (s : V) : ℒₛₑₜ-function₂[V] (fun i k : V => value (value s k) i) := by definability

/-- Names appearing at the same coordinate in a ground sequence of threads. -/
noncomputable def column (s i : V) : V :=
  parameterGraph (fun i k => value (value s k) i) (entry_def s) (domain s) i

theorem column_function {s D B i : V} (dom : domain s = D) (into : ∀ k ∈ D, value (value s k) i ∈ B) :
    column s i ∈ B ^ D := by
  change parameterGraph _ _ (domain s) i ∈ B ^ D
  rw [dom]
  exact parameterGraph_function _ _ _ _ _ into

theorem column_at {s D i k : V} (dom : domain s = D) (hk : k ∈ D) :
    value (column s i) k = value (value s k) i := by
  have entry (k : V) (hk : k ∈ D) : (⟨k,value (value s k) i⟩ₖ : V) ∈ column s i :=
    (parameterGraph_apply _ _ _ _ _ _).mpr ⟨dom.symm ▸ hk,rfl⟩
  letI := IsFunction.of_mem (column_function dom (fun k hk => mem_range_of_kpair_mem (entry k hk)))
  exact value_of_entry (entry k hk)

private theorem union_def (s : V) : ℒₛₑₜ-function₁[V] (fun i : V => ⋃ˢ range (column s i)) := by
  have := parameterGraph_definable _ (entry_def s)
  unfold column
  definability

noncomputable def fusion (s height : V) : V :=
  functionGraphOver height (fun i => ⋃ˢ range (column s i)) (union_def s)

theorem fusion_fn (s height : V) : fusion s height ∈ range (fusion s height) ^ height :=
  functionGraphOver_function _ _ _ _ fun i hi => mem_range_of_kpair_mem ((functionGraphOver_apply _ _ _ _ _).mpr ⟨hi,rfl⟩)

theorem fusion_at {s height i : V} (hi : i ∈ height) : value (fusion s height) i = ⋃ˢ range (column s i) := by
  letI := IsFunction.of_mem (fusion_fn s height)
  exact value_of_entry ((functionGraphOver_apply _ _ _ _ _).mpr ⟨hi,rfl⟩)

private theorem mem_union_column {s D i z : V} (length : domain s = D) :
    z ∈ ⋃ˢ range (column s i) ↔ ∃ k ∈ D, z ∈ value (value s k) i := by
  rw [mem_sUnion_iff]
  constructor
  · rintro ⟨b,hb,inside⟩
    obtain ⟨k,edge⟩ := mem_range_iff.mp hb
    obtain ⟨hk,same⟩ := (parameterGraph_apply _ _ _ _ _ _).mp edge
    exact ⟨k,length ▸ hk,same ▸ inside⟩
  · rintro ⟨k,hk,inside⟩
    exact ⟨_,mem_range_of_kpair_mem ((parameterGraph_apply _ _ _ _ _ _).mpr ⟨length.symm ▸ hk,rfl⟩),inside⟩

private theorem equal_restrictions {s p a b : V} (fs : IsFunction s) (fp : IsFunction p)
    (ds : domain s = b) (dp : domain p = b) (sub : a ⊆ b) (agree : ∀ i ∈ a, value s i = value p i) :
    s ↾ a = p ↾ a := by
  have side {f g : V} (ff : IsFunction f) (dd : domain f = b) (gf : IsFunction g) (dg : domain g = b)
      (same : ∀ i ∈ a, value f i = value g i) : f ↾ a ⊆ g ↾ a := by
    intro z hz
    obtain ⟨entry,i,hi,x,rfl⟩ := mem_restrict_iff.mp hz
    exact kpair_mem_restrict_iff.mpr ⟨((same i hi).symm.trans (value_of_entry entry)) ▸
      function_value_entry (IsFunction.mem_function g) (dg.symm ▸ sub i hi),hi⟩
  exact SetTheory.subset_antisymm (side fs ds fp dp agree) (side fp dp fs ds fun i hi => (agree i hi).symm)

theorem fusion_agrees {s p D : V} {a b : Ordinal V} (ab : a ≤ b) (pop : IsNonempty D)
    {P X : V} (sf : s ∈ P ^ D) (pf : p ∈ X ^ b.val) (same : ∀ k ∈ D, (value s k) ↾ a.val = p ↾ a.val)
    (typed : ∀ k ∈ D, value s k ∈ X ^ b.val) : (fusion s b.val) ↾ a.val = p ↾ a.val := by
  have dom := domain_eq_of_mem_function sf
  apply equal_restrictions (IsFunction.of_mem (fusion_fn s b.val)) (IsFunction.of_mem pf)
    (domain_eq_of_mem_function (fusion_fn s b.val)) (domain_eq_of_mem_function pf) ab
  intro i hi
  have atI (k : V) (hk : k ∈ D) : value (value s k) i = value p i :=
    (ClosedChoice.restricted_value (typed k hk) ab hi).symm.trans
      ((congrArg (fun u : V => value u i) (same k hk)).trans (ClosedChoice.restricted_value pf ab hi))
  apply mem_ext_iff.mpr
  intro z
  rw [fusion_at (ab i hi),mem_union_column dom]
  constructor
  · rintro ⟨k,hk,hz⟩
    exact atI k hk ▸ hz
  · intro hz
    obtain ⟨k,hk⟩ := pop.nonempty
    exact ⟨k,hk,(atI k hk).symm ▸ hz⟩

/-- The union of names still satisfies Easton support. Only the direct
cuts above the fixed prefix require a cofinality bound. At each such
cut the ground picks *least ordinal bounds* for the individual threads. -/
theorem fusion_support {s p steps cuts : V} {a b α : Ordinal V} (ab : a ≤ b)
    (sf : s ∈ limitPoset steps cuts b.val ^ α.val) (hp : Thread steps cuts b.val p)
    (same : (fusion s b.val) ↾ a.val = p ↾ a.val)
    (bounds : ∀ c ∈ cuts, IsOrdinal c → c ⊆ b.val → ¬c ⊆ a.val →
      ∀ f ∈ c ^ α.val, ∃ β ∈ c, range f ⊆ β) :
    Support cuts b.val (fusion s b.val) := by
  have dom := domain_eq_of_mem_function sf
  intro c hc ord cb
  by_cases ca : c ⊆ a.val
  · obtain ⟨β,hβ,empty⟩ := hp.support c hc ord cb
    refine ⟨β,hβ,fun i hi late => ?_⟩
    have k := ca i hi
    exact (ClosedChoice.restricted_value (fusion_fn s b.val) ab k).symm.trans
      ((congrArg (fun u : V => value u i) same).trans ((ClosedChoice.restricted_value hp.function ab k).trans (empty i hi late)))
  · let bound (k t : V) := t ∈ c ∧ ∀ i ∈ c, i ∉ t → value (value s k) i = ∅
    have d : ℒₛₑₜ-relation[V] bound := by unfold bound; definability
    obtain ⟨cut,cutDef,choose⟩ := definable_ordinal_selector bound d
    have pick (k : V) (hk : k ∈ α.val) : bound k (cut k) := by
      have tk := mem_limit.mp (mem_of_mem_functions sf (function_value_entry sf hk)).2
      obtain ⟨t,ht,small⟩ := tk.support c hc ord cb
      exact ((choose k).resolve_right (fun h => h.1 ⟨t,ord.of_mem ht,ht,small⟩)).2.1
    let f := functionGraphOver α.val cut cutDef
    have fn : f ∈ c ^ α.val := functionGraphOver_function _ _ _ _ fun k hk => (pick k hk).1
    obtain ⟨β,hβ,all⟩ := bounds c hc ord cb ca f fn
    refine ⟨β,hβ,fun i hi late => mem_ext_iff.mpr fun z => ?_⟩
    rw [fusion_at (cb i hi),mem_union_column dom]
    refine ⟨fun ⟨k,hk,hz⟩ => ?_,fun hz => (not_mem_empty hz).elim⟩
    have span := all (cut k) (mem_range_of_kpair_mem ((functionGraphOver_apply _ _ _ _ _).mpr ⟨hk,rfl⟩))
    have empty := (pick k hk).2 i hi (fun h => late ((ord.of_mem hβ).toIsTransitive.transitive _ span i h))
    exact empty ▸ hz

end OpenTuring.SetTheory.Forcing.Iteration
