module
public import OpenTuring.Theory.I0.ReverseOrbit

/-! Cofinality of the critical orbit at the least rank base. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono mem_cumulativeLevel)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Rank

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def orbitSupDef : SetTheorySemisentence 4 :=
  “d s N h. (∀ i ∈ N, ∀ a ∈ h, ∀ b ∈ h,
      !rankGraphEntry s i a → !rankGraphEntry s i b → a = b) ∧
    ∀ x, x ∈ d ↔ ∃ i ∈ N, ∃ a ∈ h, !rankGraphEntry s i a ∧ x ∈ a”

private theorem orbitSupDef_eval {D : V} (tr : IsTransitive D) (d s N h : StagePoint D) :
    orbitSupDef.Evalb ![d,s,N,h] ↔
      (∀ i : StagePoint D, i.val ∈ N.val → ∀ a : StagePoint D, a.val ∈ h.val →
        ∀ b : StagePoint D, b.val ∈ h.val →
        ⟨i.val,a.val⟩ₖ ∈ s.val → ⟨i.val,b.val⟩ₖ ∈ s.val → a = b) ∧
      (∀ x : StagePoint D, x.val ∈ d.val ↔ ∃ i : StagePoint D, i.val ∈ N.val ∧
        ∃ a : StagePoint D, a.val ∈ h.val ∧ ⟨i.val,a.val⟩ₖ ∈ s.val ∧ x.val ∈ a.val) := by
  simp [orbitSupDef, rankGraphEntry_eval tr, -Subtype.forall, -Subtype.exists]
  rfl

private theorem orbit_stage {γ κ g s : V} (o : RankCriticalOrbit γ κ g s)
    {n : V} (hn : n ∈ (ω : V)) : znth s n ∈ γ ∧ ⟨n,znth s n⟩ₖ ∈ s := by
  have seq : Seq s := ⟨IsFunction.of_mem o.indexed,ω,domain_eq_of_mem_function o.indexed,inferInstance⟩
  have len := seq.lh_eq_of (domain_eq_of_mem_function o.indexed)
  have edge := seq.znth (len.symm ▸ hn)
  exact ⟨(mem_of_mem_functions o.indexed edge).2,edge⟩

/-- The graph of the critical orbit is sent to its shift, so the ambient
rank map fixes the supremum of the orbit below or at its base. -/
theorem rank_graph_fixes_orbit_sup (γ : Ordinal V) {κ g s : V}
    (fn : g ∈ cumulativeLevel γ.succ.succ.val ^ cumulativeLevel γ.succ.succ.val)
    (elementary : PreservesSatisfaction (cumulativeLevel γ.succ.succ.val) (cumulativeLevel γ.succ.succ.val) g)
    (o : RankCriticalOrbit γ.val κ g s) (sIn : s ∈ cumulativeLevel γ.succ.val)
    (natIn : (ω : V) ∈ cumulativeLevel γ.succ.val) :
    ⟨⋃ˢ range s, ⋃ˢ range s⟩ₖ ∈ g := by
  let D := cumulativeLevel γ.succ.succ.val
  let tr : IsTransitive D := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  let δ := ⋃ˢ range s
  have widen : cumulativeLevel γ.succ.val ⊆ D := cumulativeLevel_mono (le_of_lt γ.succ.lt_succ)
  obtain ⟨hIn,hEdge⟩ := rank_graph_fixes_height γ fn elementary
  let h : StagePoint D := ⟨γ.val,widen _ hIn⟩
  let N : StagePoint D := ⟨ω,widen _ natIn⟩
  let S : StagePoint D := ⟨s,widen _ sIn⟩
  let f := graphMap fn
  have fixed (p : StagePoint D) (hp : ⟨p.val,p.val⟩ₖ ∈ g) : f p = p := Subtype.ext
    ((exists_unique_of_mem_function fn p.val p.property).unique (graphMap_entry fn p) hp)
  have fixH := fixed h hEdge
  have fixN := fixed N (rank_graph_fixes_omega tr fn elementary N.property)
  have nD : (ω : V) ⊆ D := tr.transitive _ N.property
  have δsub : δ ⊆ γ.val := by
    intro x hx
    obtain ⟨a,ha,hx⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i,entry⟩ := mem_range_iff.mp ha
    exact γ.ordinal.toIsTransitive.transitive a (mem_of_mem_functions o.indexed entry).2 x hx
  have δIn : δ ∈ cumulativeLevel γ.succ.val := by
    rw [OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
    exact subset_trans δsub (OpenTuring.SetTheory.Rank.ordinal_subset_level γ)
  let T : StagePoint D := ⟨δ,widen _ δIn⟩
  have sup_read (x : V) : x ∈ δ ↔ ∃ n ∈ (ω : V), x ∈ znth s n := by
    rw [mem_sUnion_iff]
    constructor
    · rintro ⟨a,ha,hxa⟩
      obtain ⟨i,entry⟩ := mem_range_iff.mp ha
      have inside := (mem_of_mem_functions o.indexed entry).1
      have unique := exists_unique_of_mem_function o.indexed i inside
      exact ⟨i,(mem_of_mem_functions o.indexed entry).1,unique.unique entry (orbit_stage o inside).2 ▸ hxa⟩
    · rintro ⟨i,hi,entry⟩
      exact ⟨znth s i,mem_range_iff.mpr ⟨i,(orbit_stage o hi).2⟩,entry⟩
  have before : orbitSupDef.Evalb ![T,S,N,h] := by
    refine (orbitSupDef_eval tr T S N h).mpr ⟨?_,?_⟩
    · intro i hi a _ b _ atA atB
      exact Subtype.ext ((exists_unique_of_mem_function o.indexed i.val hi).unique atA atB)
    · intro x
      constructor
      · intro hx
        obtain ⟨i,hi,hx⟩ := (sup_read x.val).mp hx
        have ⟨ha,entry⟩ := orbit_stage o hi
        exact ⟨⟨i,nD i hi⟩,hi,⟨znth s i,tr.transitive _ h.property _ ha⟩,ha,entry,hx⟩
      · rintro ⟨i,hi,a,_,edge,hxa⟩
        have eq := (exists_unique_of_mem_function o.indexed i.val hi).unique edge (orbit_stage o hi).2
        exact (sup_read x.val).mpr ⟨i.val,hi,eq ▸ hxa⟩
  have image := (graphMap_elementary fn elementary orbitSupDef ![T,S,N,h]).mp before
  have args : f ∘ (![T,S,N,h] : Fin 4 → StagePoint D) = ![f T,f S,N,h] := by
    funext i
    exact Fin.cases rfl (fun i => Fin.cases rfl (fun i => Fin.cases fixN
      (fun i => Fin.cases fixH (fun j => j.elim0) i) i) i) i
  rw [args] at image
  have after := (orbitSupDef_eval tr (f T) (f S) N h).mp image
  have shifted (i : StagePoint D) (hi : i.val ∈ N.val) :
      ∃ a : StagePoint D, a.val ∈ h.val ∧ a.val = znth s (succ i.val) ∧ ⟨i.val,a.val⟩ₖ ∈ (f S).val := by
    have ⟨ha,entry⟩ := orbit_stage o hi
    let a : StagePoint D := ⟨znth s i.val,tr.transitive _ h.property _ ha⟩
    have law := (graphMap_elementary fn elementary rankGraphEntry ![S,i,a]).mp
      ((rankGraphEntry_eval tr S i a).mpr entry)
    have fixedI := fixed i (rank_graph_fixes_naturals tr fn elementary nD i.val hi)
    have args : f ∘ (![S,i,a] : Fin 3 → StagePoint D) = ![f S,i,f a] := by
      rw [Matrix.fun_eq_vec_three (f ∘ _)]
      change ![f S,f i,f a] = _
      rw [fixedI]
    rw [args,rankGraphEntry_eval tr] at law
    have eq : (f a).val = znth s (succ i.val) :=
      (exists_unique_of_mem_function fn a.val a.property).unique (graphMap_entry fn a) (o.follows _ hi)
    exact ⟨f a,eq.symm ▸ (orbit_stage o (ω_succ_closed hi)).1,eq,law⟩
  have same : (f T).val = δ := by
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      let p : StagePoint D := ⟨x,tr.transitive _ (f T).property _ hx⟩
      obtain ⟨i,hi,b,hb,bEdge,hx⟩ := (after.2 p).mp hx
      obtain ⟨a,ha,eq,entry⟩ := shifted i hi
      have bEq := after.1 i hi b hb a ha bEdge entry
      exact (sup_read x).mpr ⟨succ i.val,ω_succ_closed hi,eq ▸ (bEq ▸ hx)⟩
    · intro hx
      let p : StagePoint D := ⟨x,tr.transitive _ T.property _ hx⟩
      obtain ⟨i,hi,hx⟩ := (sup_read x).mp hx
      let ii : StagePoint D := ⟨i,nD i hi⟩
      obtain ⟨a,ha,eq,entry⟩ := shifted ii hi
      have hstep := (IsOrdinal.of_mem (orbit_stage o (ω_succ_closed hi)).1).toIsTransitive.transitive
        (znth s i) (o.increases i hi) x hx
      exact (after.2 p).mpr ⟨ii,hi,a,ha,entry,eq.symm ▸ hstep⟩
  have result := graphMap_entry fn T
  change ⟨δ,(f T).val⟩ₖ ∈ g at result
  rwa [same] at result


/-- At the least rank base admitting a nontrivial embedding, the
internally indexed critical orbit is cofinal. -/
theorem rank_critical_orbit_cofinal (γ κ : Ordinal V) (closed : ∀ α < γ, α.succ < γ)
    {g s : V} (fn : g ∈ cumulativeLevel γ.succ.succ.val ^ cumulativeLevel γ.succ.succ.val)
    (elementary : PreservesSatisfaction (cumulativeLevel γ.succ.succ.val) (cumulativeLevel γ.succ.succ.val) g)
    (below : κ < γ) (moved : ⟨κ.val,κ.val⟩ₖ ∉ g)
    (o : RankCriticalOrbit γ.val κ.val g s) (sIn : s ∈ cumulativeLevel γ.succ.val)
    (least : ∀ δ : Ordinal V, δ < γ →
      let D := cumulativeLevel δ.succ.succ.val
      ∀ g ∈ D ^ D, PreservesSatisfaction D D g → ∀ p ∈ D, ⟨p,p⟩ₖ ∈ g) :
    ⋃ˢ range s = γ.val := by
  let D := cumulativeLevel γ.succ.succ.val
  let tr : IsTransitive D := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  have natBelow : (ω : V) ⊆ γ.val := by
    apply naturalNumber_induction (P := fun n => n ∈ γ.val) (by definability)
    · exact lt_of_le_of_lt (show (⊥ : Ordinal V) ≤ κ from bot_le) below
    · intro n _ prev
      exact closed (IsOrdinal.of_mem prev).toOrdinal prev
  have natIn : (ω : V) ∈ cumulativeLevel γ.succ.val := by
    rw [OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
    exact subset_trans natBelow (OpenTuring.SetTheory.Rank.ordinal_subset_level γ)
  let sup := ⋃ˢ range s
  have ord : IsOrdinal sup := IsOrdinal.sUnion (fun a ha => by
    obtain ⟨i,entry⟩ := mem_range_iff.mp ha
    exact IsOrdinal.of_mem (mem_of_mem_functions o.indexed entry).2)
  let δ := ord.toOrdinal
  have le : δ ≤ γ := by
    intro x hx
    obtain ⟨a,ha,inside⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i,entry⟩ := mem_range_iff.mp ha
    exact γ.ordinal.toIsTransitive.transitive a (mem_of_mem_functions o.indexed entry).2 x inside
  rcases eq_or_lt_of_le le with eq | early
  · exact congrArg Ordinal.val eq
  · exfalso
    have wide : cumulativeLevel γ.val ⊆ D :=
      cumulativeLevel_mono (le_of_lt (γ.lt_succ.trans γ.succ.lt_succ))
    have small (a : Ordinal V) (ha : a < γ) : a.val ∈ D := wide _ (OpenTuring.SetTheory.Rank.ordinal_subset_level γ _ ha)
    have d1 := closed δ early
    have d2 := closed δ.succ d1
    have df := rank_graph_fixes_orbit_sup γ fn elementary o sIn natIn
    have first := rank_graph_maps_succ tr fn elementary (small δ early) (small δ.succ d1) df
    have second := rank_graph_maps_succ tr fn elementary (small δ.succ d1) (small δ.succ.succ d2) first
    have levelFixed := rank_graph_preserves_levels γ closed fn elementary d2 d2 second
    let B := cumulativeLevel δ.succ.succ.val
    have inD : B ∈ D := wide _ ((mem_cumulativeLevel γ).mpr ⟨δ.succ.succ.val,d2,subset_refl _⟩)
    obtain ⟨k,kFn,entry,kElem⟩ := fixed_transitive_restriction fn elementary tr tr
      (OpenTuring.SetTheory.Rank.level_transitive δ.succ.succ) inD levelFixed
    have κδ : κ < δ := by
      have grows := o.increases 0 zero_mem_ω
      rw [o.starts] at grows
      exact mem_sUnion_iff.mpr ⟨_,mem_range_iff.mpr
        ⟨succ 0,(orbit_stage o (ω_succ_closed zero_mem_ω)).2⟩,grows⟩
    have inB : κ.val ∈ B := OpenTuring.SetTheory.Rank.ordinal_subset_level δ.succ.succ _
      (κδ.trans (δ.lt_succ.trans δ.succ.lt_succ))
    exact moved ((entry κ.val inB κ.val).mp (least δ early k kFn kElem κ.val inB))

end OpenTuring.Theory.I0
