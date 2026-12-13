module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingSmallDomains
public import OpenTuring.SetTheory.Forcing.Rank.ClosedChoice

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.OrdinalChoice OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A short family of Levy conditions has a union condition when its
members agree on every shared coordinate. -/
theorem levy_union_compatible (γ α : Ordinal V) (reg : RegularLength γ.val) (positive : (0 : V) ∈ γ.val)
    (before : α < γ) (dc : HistoryChoice α.val) {X s : V}
    (fn : s ∈ levy γ.val X ^ α.val)
    (compatible : ∀ i ∈ α.val, ∀ j ∈ α.val, ∀ u v w : V,
      (⟨u,v⟩ₖ : V) ∈ value s i → (⟨u,w⟩ₖ : V) ∈ value s j → v = w) :
    ⋃ˢ range s ∈ levy γ.val X := by
  let Q := levy γ.val X
  letI := IsFunction.of_mem fn
  let F := range s
  let g := ⋃ˢ F
  have listed (i : V) (hi : i ∈ α.val) := function_value_entry fn hi
  have condition {a : V} (ha : a ∈ F) : a ∈ Q := range_subset_of_mem_function fn a ha
  have cover (i : V) (hi : i ∈ domain g) : ∃ a ∈ F, i ∈ domain a := by
    obtain ⟨y,edge⟩ := mem_domain_iff.mp hi
    obtain ⟨a,ha,hit⟩ := mem_sUnion_iff.mp edge
    exact ⟨a,ha,mem_domain_of_kpair_mem hit⟩
  have included (a : V) (ha : a ∈ F) : domain a ⊆ domain g := by
    intro i hi
    obtain ⟨y,hit⟩ := mem_domain_iff.mp hi
    exact mem_domain_of_kpair_mem (mem_sUnion_iff.mpr ⟨a,ha,hit⟩)
  have gf : g ∈ range g ^ domain g := by
    apply mem_function.intro
    · intro z hz
      obtain ⟨p,hp,inside⟩ := mem_sUnion_iff.mp hz
      obtain ⟨u,_,v,_,rfl⟩ := mem_prod_iff.mp ((mem_levy.mp (condition hp)).1 z inside)
      exact kpair_mem_iff.mpr ⟨mem_domain_of_kpair_mem hz,mem_range_of_kpair_mem hz⟩
    · intro u hu
      obtain ⟨v,entry⟩ := mem_domain_iff.mp hu
      refine ⟨v,entry,fun w other => ?_⟩
      obtain ⟨p,hp,low⟩ := mem_sUnion_iff.mp other
      obtain ⟨q,hq,high⟩ := mem_sUnion_iff.mp entry
      obtain ⟨i,ip⟩ := mem_range_iff.mp hp
      obtain ⟨j,jq⟩ := mem_range_iff.mp hq
      exact compatible i (mem_of_mem_functions fn ip).1 j (mem_of_mem_functions fn jq).1 u w v
        ((value_of_entry ip).symm ▸ low) ((value_of_entry jq).symm ▸ high)
  let doms (i : V) := domain (value s i)
  have defD : ℒₛₑₜ-function₁[V] doms := by unfold doms; definability
  have allSmall (i : V) (hi : i ∈ α.val) : SmallDomain γ.val (doms i) :=
    (mem_levy.mp (mem_of_mem_functions fn (listed i hi)).2).2.2.1
  have domains : domain g = ⋃ˢ repl doms defD α.val := by
    apply mem_ext_iff.mpr
    intro i
    constructor
    · intro hi
      obtain ⟨a,ha,found⟩ := cover i hi
      obtain ⟨j,hit⟩ := mem_range_iff.mp ha
      exact mem_sUnion_iff.mpr ⟨doms j,(repl_spec defD).mpr ⟨j,(mem_of_mem_functions fn hit).1,rfl⟩,
        (by change i ∈ domain (value s j); rwa [value_of_entry hit])⟩
    · intro hi
      obtain ⟨d,hd,inside⟩ := mem_sUnion_iff.mp hi
      obtain ⟨j,hj,rfl⟩ := (repl_spec defD).mp hd
      exact included (value s j) (mem_range_of_kpair_mem (listed j hj)) i inside
  have valid : g ∈ Q := by
    apply mem_levy.mpr
    refine ⟨fun z hz => ?_,IsFunction.of_mem gf,domains.symm ▸
      small_indexed_union reg positive before dc doms defD allSmall,
      fun i a y edge => ?_⟩
    · obtain ⟨a,ha,inside⟩ := mem_sUnion_iff.mp hz
      exact (mem_levy.mp (condition ha)).1 z inside
    · obtain ⟨q,hq,inside⟩ := mem_sUnion_iff.mp edge
      exact (mem_levy.mp (condition hq)).2.2.2 i a y inside
  exact valid

/-- The union provides a uniform lower bound of an increasing chain. -/
theorem levy_union_mem (γ α : Ordinal V) (reg : RegularLength γ.val) (positive : (0 : V) ∈ γ.val)
    (before : α < γ) (dc : HistoryChoice α.val) {X s : V}
    (fn : s ∈ levy γ.val X ^ α.val)
    (increasing : ∀ i ∈ α.val, ∀ j ∈ i, value s j ⊆ value s i) :
    ⋃ˢ range s ∈ levy γ.val X := by
  letI := IsFunction.of_mem fn
  apply levy_union_compatible γ α reg positive before dc fn
  intro i hi j hj u v w first second
  have function (k : V) (hk : k ∈ α.val) : IsFunction (value s k) :=
    (mem_levy.mp (mem_of_mem_functions fn (function_value_entry fn hk)).2).2.1
  rcases lt_trichotomy (α.ordinal.of_mem hi).toOrdinal (α.ordinal.of_mem hj).toOrdinal with ij | eq | ji
  · exact IsFunction.unique (hf := function j hj) (increasing j hj i ij _ first) second
  · have same : i = j := congrArg Ordinal.val eq
    subst j
    exact IsFunction.unique (hf := function i hi) first second
  · exact IsFunction.unique (hf := function i hi) first (increasing i hi j ji _ second)

/-- Through every length κ<γ, the actual reverse-inclusion iterand
is closed. The union of the chain gives its lower bound; DC at each
shorter length allows its domains to be enumerated inside the ground. -/
theorem levy_closed_through (γ κ : Ordinal V) (reg : RegularLength γ.val) (positive : (0 : V) ∈ γ.val)
    (before : κ < γ) (dc : ∀ α : Ordinal V, α < γ → HistoryChoice α.val) (X : V) :
    ClosedChoice.ClosedThrough (levy γ.val X) (extensionOrder (levy γ.val X)) κ := by
  let Q := levy γ.val X
  intro p hp α ακ s fn chain
  by_cases empty : α.val = ∅
  · exact ⟨p,hp,extensionOrder_refl Q p hp,fun i hi => (not_mem_empty (empty ▸ hi)).elim⟩
  have valid := levy_union_mem γ α reg positive (lt_of_le_of_lt ακ before) (dc α (lt_of_le_of_lt ακ before)) fn
    (fun i hi j ji => (extensionOrder_iff.mp ((chain i hi).2 j ji)).2.2)
  let g := ⋃ˢ range s
  have listed (i : V) (hi : i ∈ α.val) := function_value_entry fn hi
  have extendsAll {i : V} (hi : i ∈ α.val) : value s i ⊆ g :=
    fun z hz => mem_sUnion_iff.mpr ⟨value s i,mem_range_of_kpair_mem (listed i hi),hz⟩
  obtain ⟨i,hi⟩ := (ne_empty_iff_isNonempty.mp empty).nonempty
  exact ⟨g,valid,extensionOrder_iff.mpr ⟨valid,hp,subset_trans (extensionOrder_iff.mp (chain i hi).1).2.2 (extendsAll hi)⟩,
    fun i hi => extensionOrder_iff.mpr ⟨valid,(mem_of_mem_functions fn (listed i hi)).2,extendsAll hi⟩⟩

end OpenTuring.SetTheory.Forcing
