module
public import OpenTuring.SetTheory.Choice.OrdinalSelector
public import OpenTuring.Theory.I0.ReverseSelection
public import OpenTuring.SetTheory.Choice.OrdinalCover
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.SetTheory.Classes.RelativeConstructibleFormulas

/-! Transport carrier-bounded selection through an ordinal cover. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Rank (boundedCollection_of_zf)

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_set_stage)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Choice OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Recursion
open OpenTuring.SetTheory.Rank OpenTuring.FirstOrder.MembershipFragment

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {X U : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "W" => ConstructiblePoint X
local notation "C" => basePoint X

/-- The least available ordinal in a bounded definable search is
selected by a constructible graph. -/
theorem representative_least_index {θ : Ordinal W} {P : W → W → Prop}
    (described : ℒₛₑₜ-relation[W] P) :
    ∃ f : Representative X, ∀ t ∈ C, (∃ a ∈ θ.val, P t a) →
      value f.graph t ∈ θ.val ∧ P t (value f.graph t) := by
  let Q (t i : W) := i ∈ θ.val ∧ P t i
  have d : ℒₛₑₜ-relation[W] Q := by unfold Q; definability
  obtain ⟨index, defined, selects⟩ := definable_ordinal_selector Q d
  refine ⟨Representative.ofDefinable index defined, fun t ht existsIndex => ?_⟩
  obtain ⟨i, hi, works⟩ := existsIndex
  have chosen := (selects t).resolve_right fun no => no.1 ⟨i, θ.ordinal.of_mem hi, hi, works⟩
  rw [Representative.ofDefinable_value index defined t ht]
  exact chosen.2.1

/-- A selector for relations on the carrier gives a selector for
witnesses bounded by any set with an ordinal cover by the carrier. -/
theorem rank_measure_select_of_cover (filter : ConstructibleUltrafilter X U)
    (select : ∀ R : W, Large U (fun t => ∃ x ∈ C, (⟨t,x⟩ₖ : W) ∈ R) →
      ∃ f : Representative X, Large U (fun t => (⟨t,value f.graph t⟩ₖ : W) ∈ R))
    {P : W → W → Prop} (described : ℒₛₑₜ-relation[W] P) {S : W}
    (cover : OrdinalCover C S) (available : Large U (fun t => ∃ y ∈ S, P t y)) :
    ∃ f : Representative X, Large U (fun t => P t (value f.graph t)) := by
  obtain ⟨θ,h,fn,onto⟩ := cover
  let candidate (x a : W) : W := value h ⟨x,a⟩ₖ
  have candidateDef : ℒₛₑₜ-function₂[W] candidate :=
    DefinableFunction₂.comp (F := value) (DefinableFunction.const h)
      (DefinableFunction₂.comp (F := kpair) (DefinableFunction.projection 0) (DefinableFunction.projection 1))
  let Found (t x : W) := ∃ a ∈ θ.val, P t (candidate x a)
  have foundDef : ℒₛₑₜ-relation[W] Found := by
    have bounded : (ℒₛₑₜ).Definable (fun v : Fin 3 → W => v 0 ∈ θ.val) :=
      DefinableRel.comp (P := Membership.mem) (DefinableFunction.const θ.val) (DefinableFunction.projection 0)
    have selected : (ℒₛₑₜ).Definable (fun v : Fin 3 → W => P (v 1) (candidate (v 2) (v 0))) :=
      DefinableRel.comp (P := P) (DefinableFunction.projection 1)
        (DefinableFunction₂.comp (F := candidate) (DefinableFunction.projection 2) (DefinableFunction.projection 0))
    exact Definable.exs (bounded.and selected)
  let R := boundedRelationGraph C C Found foundDef
  have reads (t x : W) : (⟨t,x⟩ₖ : W) ∈ R ↔ t ∈ C ∧ x ∈ C ∧ Found t x :=
    boundedRelationGraph_reads
  obtain ⟨A,measured,witnesses⟩ := available
  have sub := (filter.confined A.val measured).1
  have candidates : Large U (fun t => ∃ x ∈ C, (⟨t,x⟩ₖ : W) ∈ R) := by
    refine ⟨A,measured,fun t ht => ?_⟩
    obtain ⟨y,hy,accepts⟩ := witnesses t ht
    obtain ⟨q,entry⟩ := mem_range_iff.mp (onto.symm ▸ hy)
    obtain ⟨x,hx,a,ha,rfl⟩ := mem_prod_iff.mp (mem_of_mem_functions fn entry).1
    have eq : candidate x a = y := value_eq_of_unique entry
      (fun _ other => (exists_unique_of_mem_function fn _ (mem_prod_iff.mpr ⟨x,hx,a,ha,rfl⟩)).unique other entry)
    exact ⟨x,hx,(reads t x).mpr ⟨sub t.val ht,hx,a,ha,eq.symm ▸ accepts⟩⟩
  obtain ⟨g,B,large,picked⟩ := select R candidates
  let chosen (t : W) := value g.graph t
  have chosenDef : ℒₛₑₜ-function₁[W] chosen :=
    DefinableFunction₂.comp (F := value) (DefinableFunction.const g.graph) (DefinableFunction.projection 0)
  let ordinalChoice (t a : W) := P t (candidate (chosen t) a)
  have ordinalDef : ℒₛₑₜ-relation[W] ordinalChoice := by
    let := chosenDef
    exact DefinableRel.comp (P := P) (DefinableFunction.projection 0)
      (DefinableFunction₂.comp (F := candidate)
        (DefinableFunction₁.comp (F := chosen) (DefinableFunction.projection 0))
        (DefinableFunction.projection 1))
  obtain ⟨n,least⟩ := representative_least_index (θ := θ) ordinalDef
  let output (t : W) := candidate (chosen t) (value n.graph t)
  have outDef : ℒₛₑₜ-function₁[W] output :=
    DefinableFunction₂.comp (F := candidate) chosenDef
      (DefinableFunction₂.comp (F := value) (DefinableFunction.const n.graph) (DefinableFunction.projection 0))
  refine ⟨Representative.ofDefinable output outDef,B,large,fun t ht => ?_⟩
  obtain ⟨carrier,_,hit⟩ := (reads t (chosen t)).mp (picked t ht)
  have yes := (least t carrier hit).2
  rw [Representative.ofDefinable_value output outDef t carrier]
  exact yes


omit [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- Ambient collection bounds constructible witnesses for a definable
relation on a set of inputs, while retaining the internal witnesses. -/
theorem class_definable_witness_bound (A : W) {P : W → W → Prop}
    (described : ℒₛₑₜ-relation[W] P) :
    ∃ S : W, ∀ t ∈ A, (∃ y, P t y) → ∃ y ∈ S, P t y := by
  obtain ⟨q,reads⟩ := described.definable
  obtain ⟨n,p,params,lowered⟩ := with_parameters q
  let terms : Fin (n + 2) → SetTheorySemiterm V 2 :=
    #0 :> #1 :> fun i : Fin n => &((params i).val)
  let ambient := Rew.subst terms ▹ relativize X (toFormula p)
  let R (a b : V) := RelativeConstructible X b ∧ ambient.Eval ![a,b] id
  have ambientDef : ℒₛₑₜ-relation[V] (fun a b => ambient.Eval ![a,b] id) :=
    ⟨ambient, fun v => by
      change ambient.Eval v id ↔ ambient.Eval ![v 0,v 1] id
      rw [show ![v 0,v 1] = v from (Matrix.fun_eq_vec_two v).symm]⟩
  have RDef : ℒₛₑₜ-relation[V] R := by
    let : ℒₛₑₜ-relation[V] RelativeConstructible := (relativeConstructible_defines (V := V)).to_definable
    exact (DefinableRel.comp (P := RelativeConstructible) (DefinableFunction.const X)
      (DefinableFunction.projection 1)).and ambientDef
  have law (a b : W) : R a.val b.val ↔ P a b := by
    rw [show R a.val b.val ↔ ambient.Eval ![a.val,b.val] id by exact and_iff_right b.property]
    have args : Semiterm.val (![a.val,b.val] : Fin 2 → V) id ∘ terms =
        Subtype.val ∘ attach (![a,b] : Fin 2 → W) params := by
      rw [show (![a,b] : Fin 2 → W) = Fin.cases a (Fin.cases b ![]) from rfl,
        attach_cons,attach_cons,attach_empty]
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
    change ((Rew.subst terms) ▹ relativize X (toFormula p)).Eval ![a.val,b.val] id ↔ _
    rw [Semiformula.eval_substs,args]
    exact ((relativize_eval X (toFormula p) _).trans (toFormula_eval p _)).trans
      ((lowered ![a,b]).trans (reads ![a,b]))
  obtain ⟨bounds,collects⟩ := boundedCollection_of_zf R RDef A.val
  let kept := sep bounds (RelativeConstructible X) (by
    let : ℒₛₑₜ-relation[V] RelativeConstructible := (relativeConstructible_defines (V := V)).to_definable
    exact DefinableRel.comp (P := RelativeConstructible) (DefinableFunction.const X) (DefinableFunction.projection 0))
  obtain ⟨stage,contained⟩ := class_set_stage (A := kept) (fun _ h => (mem_sep_iff.mp h).2)
  let S : W := ⟨relativeConstructibleStage X stage.val,stage_in_class X stage⟩
  refine ⟨S,fun t ht available => ?_⟩
  obtain ⟨b,found⟩ := available
  obtain ⟨y,hy,r⟩ := collects t.val ht ⟨b.val,(law t b).mpr found⟩
  let chosen : W := ⟨y,r.1⟩
  exact ⟨chosen,contained y (mem_sep_iff.mpr ⟨hy,r.1⟩),(law t chosen).mp r⟩


/-- When the constructible carrier ordinal-covers every nonempty set,
carrier-bounded selection gives existential selection for all definable
relations in the constructible class. -/
theorem rank_measure_select_of_covers (filter : ConstructibleUltrafilter X U)
    (select : ∀ R : W, Large U (fun t => ∃ x ∈ C, (⟨t,x⟩ₖ : W) ∈ R) →
      ∃ f : Representative X, Large U (fun t => (⟨t,value f.graph t⟩ₖ : W) ∈ R))
    (covers : ∀ S : W, IsNonempty S → OrdinalCover C S)
    {P : W → W → Prop} (described : ℒₛₑₜ-relation[W] P)
    (available : Large U (fun t => ∃ y, P t y)) :
    ∃ f : Representative X, Large U (fun t => P t (value f.graph t)) := by
  obtain ⟨A,large,witnesses⟩ := available
  obtain ⟨S,bounds⟩ := class_definable_witness_bound A described
  have choices (t : W) (ht : t ∈ A) : ∃ y ∈ S, P t y := bounds t ht (witnesses t ht)
  have populated : IsNonempty S := by
    have popA : IsNonempty A.val := by
      rw [isNonempty_def]
      by_contra none
      apply (filter.confined A.val large).2.2
      exact isEmpty_iff_eq_empty.mp fun x hx => none ⟨x,hx⟩
    obtain ⟨t,ht⟩ := popA.nonempty
    obtain ⟨y,hy,_⟩ := choices ⟨t,class_mem A.property ht⟩ ht
    exact ⟨⟨y,hy⟩⟩
  exact rank_measure_select_of_cover filter select described (covers S populated) ⟨A,large,choices⟩

end OpenTuring.Theory.I0
