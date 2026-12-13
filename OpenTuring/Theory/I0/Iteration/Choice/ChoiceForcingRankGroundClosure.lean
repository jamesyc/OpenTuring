module
public import OpenTuring.SetTheory.FoundationSchemas
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankGroundSyntax

@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.RankGround
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono mem_cumulativeLevel)
open OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.Graphs
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
abbrev Points (α : Ordinal V) := Domain (fun x y : V => x ∈ y) (cumulativeLevel α.val)

theorem rank_nonempty (α : Ordinal V) (infinite : Ordinal.ω (V := V) < α) : Nonempty (Points α) :=
  ⟨⟨ω,(OpenTuring.SetTheory.Rank.ordinal_mem_level_iff _ _).mpr infinite⟩⟩

theorem subset_small (α : Ordinal V) {x y : V} (hx : x ∈ cumulativeLevel α.val) (sub : y ⊆ x) :
    y ∈ cumulativeLevel α.val := by
  obtain ⟨b,hb,small⟩ := (mem_cumulativeLevel α).mp hx
  exact (mem_cumulativeLevel α).mpr ⟨b,hb,subset_trans sub small⟩

private theorem pair_small (α : Ordinal V) (cl : OpenTuring.SetTheory.Rank.SuccClosed α) (x y : Points α) :
    ({x.val,y.val} : V) ∈ cumulativeLevel α.val := by
  obtain ⟨b,hb,bx⟩ := (mem_cumulativeLevel α).mp x.property
  obtain ⟨c,hc,cy⟩ := (mem_cumulativeLevel α).mp y.property
  let β := (α.ordinal.of_mem hb).toOrdinal
  let δ := (α.ordinal.of_mem hc).toOrdinal
  let θ := max β δ
  have small : θ < α := max_lt_iff.mpr ⟨hb,hc⟩
  have xIn : x.val ∈ cumulativeLevel θ.succ.val := by
    rw [OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
    exact subset_trans bx (cumulativeLevel_mono (le_max_left β δ))
  have yIn : y.val ∈ cumulativeLevel θ.succ.val := by
    rw [OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
    exact subset_trans cy (cumulativeLevel_mono (le_max_right β δ))
  refine (mem_cumulativeLevel α).mpr ⟨θ.succ.val,cl θ small,fun z hz => ?_⟩
  rcases mem_insert.mp hz with rfl | eq
  · exact xIn
  · exact (mem_singleton_iff.mp eq).symm ▸ yIn

theorem power_small (α : Ordinal V) (cl : OpenTuring.SetTheory.Rank.SuccClosed α) (x : Points α) :
    ℘ x.val ∈ cumulativeLevel α.val := by
  obtain ⟨b,hb,bx⟩ := (mem_cumulativeLevel α).mp x.property
  let β := (α.ordinal.of_mem hb).toOrdinal
  refine (mem_cumulativeLevel α).mpr ⟨β.succ.val,cl β hb,fun z hz => ?_⟩
  rw [OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
  exact subset_trans (mem_power_iff.mp hz) bx

theorem union_small (α : Ordinal V) (x : Points α) : ⋃ˢ x.val ∈ cumulativeLevel α.val := by
  obtain ⟨b,hb,bx⟩ := (mem_cumulativeLevel α).mp x.property
  refine (mem_cumulativeLevel α).mpr ⟨b,hb,fun z hz => ?_⟩
  obtain ⟨y,hy,hit⟩ := mem_sUnion_iff.mp hz
  exact (OpenTuring.SetTheory.Rank.level_transitive (α.ordinal.of_mem hb).toOrdinal).transitive y (bx y hy) z hit

theorem basic (α : Ordinal V) [Nonempty (Points α)] (cl : OpenTuring.SetTheory.Rank.SuccClosed α) (infinite : Ordinal.ω (V := V) < α) :
    (Points α)↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧 := by
  let T := cumulativeLevel α.val
  have tr := OpenTuring.SetTheory.Rank.level_transitive α
  have omegaIn : (ω : V) ∈ T := (OpenTuring.SetTheory.Rank.ordinal_mem_level_iff _ _).mpr infinite
  constructor
  intro σ ax
  cases ax with
  | equality _ h => exact Theory.models (Points α) (𝗘𝗤 ℒₛₑₜ) h
  | empty_set =>
    simp [models_iff,isEmpty,-Subtype.forall,-Subtype.exists]
    exact ⟨⟨∅,tr.transitive _ omegaIn _ empty_mem_ω⟩,fun _ => not_mem_empty⟩
  | extensionality =>
    simp [models_iff,-Subtype.forall,-Subtype.exists]
    intro a b
    refine ⟨fun h z => h ▸ Iff.rfl,fun all => Subtype.ext (mem_ext_iff.mpr fun z =>
      ⟨fun h => (all ⟨z,tr.transitive _ a.property _ h⟩).mp h,
       fun h => (all ⟨z,tr.transitive _ b.property _ h⟩).mpr h⟩)⟩
  | pairing =>
    simp [models_iff,-Subtype.forall,-Subtype.exists]
    intro a b
    refine ⟨⟨{a.val,b.val},pair_small α cl a b⟩,fun z => ?_⟩
    change z.val ∈ ({a.val,b.val} : V) ↔ z = a ∨ z = b
    simp [Subtype.ext_iff]
  | union =>
    simp [models_iff,-Subtype.forall,-Subtype.exists]
    intro a
    refine ⟨⟨⋃ˢ a.val,union_small α a⟩,fun z => ?_⟩
    change z.val ∈ ⋃ˢ a.val ↔ ∃ y : Points α, y.val ∈ a.val ∧ z.val ∈ y.val
    exact mem_sUnion_iff.trans ⟨fun ⟨y,hy,hz⟩ => ⟨⟨y,tr.transitive _ a.property _ hy⟩,hy,hz⟩,fun ⟨y,hy,hz⟩ => ⟨y.val,hy,hz⟩⟩
  | power_set =>
    simp [models_iff,isSubsetOf,-Subtype.forall,-Subtype.exists]
    intro a
    refine ⟨⟨℘ a.val,power_small α cl a⟩,fun z => ?_⟩
    change z.val ∈ ℘ a.val ↔ ∀ y : Points α, y.val ∈ z.val → y.val ∈ a.val
    exact mem_power_iff.trans ⟨fun sub y h => sub y.val h,fun all y h => all ⟨y,tr.transitive _ z.property _ h⟩ h⟩
  | infinity =>
    simp [models_iff,isEmpty,isSucc,Rew.q_subst,Matrix.comp_vecCons',Function.comp_def,-Subtype.forall,-Subtype.exists]
    refine ⟨⟨ω,omegaIn⟩,fun e empty => ?_,fun a ha b eq => ?_⟩
    · have same : e.val = ∅ := mem_ext_iff.mpr fun z => ⟨fun hz => (empty ⟨z,tr.transitive _ e.property _ hz⟩ hz).elim,fun hz => (not_mem_empty hz).elim⟩
      change e.val ∈ (ω : V)
      exact same.symm ▸ empty_mem_ω
    · have same : b.val = succ a.val := by
        apply mem_ext_iff.mpr
        intro z
        rw [mem_succ_iff]
        constructor
        · intro hz
          let c : Points α := ⟨z,tr.transitive _ b.property _ hz⟩
          exact ((eq c).mp hz).imp (congrArg Subtype.val) id
        · rintro (rfl | hz)
          · exact (eq a).mpr (.inl rfl)
          · exact (eq ⟨z,tr.transitive _ a.property _ hz⟩).mpr (.inr hz)
      change b.val ∈ (ω : V)
      exact same.symm ▸ ω_succ_closed (show a.val ∈ (ω : V) from ha)
  | foundation =>
    simp [models_iff,isNonempty,Rew.q_subst,Matrix.comp_vecCons',Function.comp_def,-Subtype.forall,-Subtype.exists]
    intro a w hw
    let : IsNonempty a.val := ⟨w.val,hw⟩
    obtain ⟨y,hy,min⟩ := SetTheory.foundation a.val
    exact ⟨⟨y,tr.transitive _ a.property _ hy⟩,hy,fun z hz => min z.val hz⟩

/-- A limit rank above ω satisfies ZF as soon as the range of every
set function from a small domain into the rank is again small. -/
theorem zf_of_ranges (α : Ordinal V) [Nonempty (Points α)] (cl : OpenTuring.SetTheory.Rank.SuccClosed α)
    (infinite : Ordinal.ω (V := V) < α)
    (ranges : ∀ A ∈ cumulativeLevel α.val, ∀ g ∈ cumulativeLevel α.val ^ A, range g ∈ cumulativeLevel α.val) :
    (Points α)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  let T := cumulativeLevel α.val
  let W := Points α
  have tr := OpenTuring.SetTheory.Rank.level_transitive α
  apply OpenTuring.SetTheory.models_zf_of_schemas (basic α cl infinite)
  · intro A P defP
    obtain ⟨R,d,reads⟩ := lift_definable (fun v : Fin 1 → W => P (v 0)) defP
    have dec : ℒₛₑₜ-predicate[V] (fun a => R ![a]) :=
      d.of_iff (fun v => by rw [Matrix.fun_eq_vec_one v]; rfl)
    let B := sep A.val (fun a => R ![a]) dec
    refine ⟨⟨B,subset_small α A.property (fun _ h => (mem_sep_iff.mp h).1)⟩,fun x => ?_⟩
    change x.val ∈ B ↔ x.val ∈ A.val ∧ P x
    exact mem_sep_iff.trans (and_congr_right fun _ => by simpa using reads ![x])
  · intro A R defR total
    obtain ⟨U,d,read⟩ := lift_definable (fun v : Fin 2 → W => R (v 0) (v 1)) defR
    let rel (x y : V) := y ∈ T ∧ U ![x,y]
    have uv : ℒₛₑₜ-relation[V] (fun x y => U ![x,y]) := d.of_iff fun v => by rw [Matrix.fun_eq_vec_two v]; rfl
    have dr : ℒₛₑₜ-relation[V] rel := by unfold rel; definability
    have law (x y : W) : rel x.val y.val ↔ R x y :=
      (and_iff_right y.property).trans (by simpa using read ![x,y])
    have unique (x : V) (hx : x ∈ A.val) : ∃! y, rel x y := by
      let u : W := ⟨x,tr.transitive _ A.property _ hx⟩
      obtain ⟨v,hv,only⟩ := total u
      exact ⟨v.val,(law u v).mpr hv,fun z hz => congrArg Subtype.val (only ⟨z,hz.1⟩ ((law _ _).mp hz))⟩
    obtain ⟨g,fn,edges⟩ := relation_graph_exists A.val T rel dr unique (fun _ _ _ h => h.1)
    let B : W := ⟨range g,ranges A.val A.property g fn⟩
    refine ⟨B,fun y => ?_⟩
    change y.val ∈ range g ↔ ∃ x : W, x.val ∈ A.val ∧ R x y
    constructor
    · intro hy
      obtain ⟨x,h⟩ := mem_range_iff.mp hy
      have hx := (mem_of_mem_functions fn h).1
      let u : W := ⟨x,tr.transitive _ A.property x hx⟩
      exact ⟨u,hx,(law _ _).mp ((edges x hx y.val).mp h)⟩
    · rintro ⟨x,hx,h⟩
      exact mem_range_of_kpair_mem ((edges _ hx _).mpr ((law _ _).mpr h))

end OpenTuring.Theory.I0.Iteration.RankGround
