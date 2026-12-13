module
public import OpenTuring.SetTheory.Choice.CodedOrdinalCover
public import OpenTuring.SetTheory.Choice.CoveredSuccessors
public import OpenTuring.Theory.I0.Iteration.Limit.CarrierLimit
public import Mathlib.Tactic.FinCases

public section

open OpenTuring.SetTheory.Graphs (function_value_entry)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.Theory.I0.Iteration
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The newest factor acts first in Cramer's inverse composition
(section 2.1 of Inverse Limit Reflection and the Structure of L(Vλ+1)). -/
@[expose] def prefixBlueprint : NaturalNumberRec.Blueprint 2 where
  zero := “f S maps. !identity.dfn f S”
  succ := “f prev n S maps. ∃ g, !znth.dfn g maps n ∧ !composeDef f g prev”

@[expose] noncomputable def prefixConstruction : NaturalNumberRec.Construction V prefixBlueprint where
  zero v := SetTheory.identity (v 0)
  succ v n prev := compose (znth (v 1) n) prev
  zero_defined := .mk fun v => by simp [prefixBlueprint,identity.defined.iff]
  succ_defined := .mk fun v => by
    simp [prefixBlueprint,znth.defined.iff,compose_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

@[expose] noncomputable def inversePrefix (S maps n : V) : V := prefixConstruction.result ![S,maps] n

theorem inversePrefix_definable (S maps : V) : ℒₛₑₜ-function₁[V] (inversePrefix S maps) := by
  refine ⟨⟨prefixBlueprint.resultDef.emb/[#0,#1,&S,&maps],?_⟩⟩
  intro v
  simp [inversePrefix,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
  let args : Fin 4 → V := ![v 0,v 1,S,maps]
  have read := (prefixConstruction.result_defined (V := V)).iff args
  change prefixBlueprint.resultDef.Evalb args ↔ v 0 = prefixConstruction.result (fun i : Fin 2 => args i.succ.succ) (v 1) at read
  have eq : (fun i : Fin 2 => args i.succ.succ) = ![S,maps] := by funext i; fin_cases i <;> rfl
  rw [eq] at read
  simpa only [args,Semiformula.Evalb.eq_1,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const] using read

theorem inversePrefix_zero (S maps : V) : inversePrefix S maps 0 = SetTheory.identity S :=
  prefixConstruction.result_zero ![S,maps]

theorem inversePrefix_succ (S maps : V) {n : V} (hn : n ∈ (ω : V)) :
    inversePrefix S maps (SetTheory.succ n) = compose (znth maps n) (inversePrefix S maps n) :=
  prefixConstruction.result_succ ![S,maps] hn

theorem prefix_function {S maps : V} (sys : CarrierSystem S maps) :
    ∀ n ∈ (ω : V), inversePrefix S maps n ∈ S ^ S := by
  have := inversePrefix_definable S maps
  apply naturalNumber_induction (fun n => inversePrefix S maps n ∈ S ^ S) (by definability)
  · rw [inversePrefix_zero]
    exact identity_mem_function S
  · intro n hn ih
    rw [inversePrefix_succ S maps hn]
    exact compose_function (sys.function n hn) ih

theorem prefix_apply {S maps : V} (sys : CarrierSystem S maps) {n x : V} (hn : n ∈ (ω : V)) (hx : x ∈ S) :
    value (inversePrefix S maps (SetTheory.succ n)) x =
      value (inversePrefix S maps n) (value (znth maps n) x) := by
  letI := IsFunction.of_mem (prefix_function sys _ (ω_succ_closed hn))
  apply value_of_entry
  rw [inversePrefix_succ S maps hn]
  exact kpair_mem_compose_iff.mpr ⟨_,function_value_entry (sys.function n hn) hx,
    function_value_entry (prefix_function sys n hn) (range_subset_of_mem_function (sys.function n hn) _ (value_mem_range (sys.function n hn) hx))⟩

theorem prefix_compares {S maps : V} (sys : CarrierSystem S maps) {R : V → V → Prop} (defined : ℒₛₑₜ-relation[V] R)
    (step : ∀ n ∈ (ω : V), ∀ x ∈ S, ∀ y ∈ S, R x y ↔ R (value (znth maps n) x) (value (znth maps n) y)) :
    ∀ n ∈ (ω : V), ∀ x ∈ S, ∀ y ∈ S, R x y ↔ R (value (inversePrefix S maps n) x) (value (inversePrefix S maps n) y) := by
  let P (n : V) := ∀ x ∈ S, ∀ y ∈ S, R x y ↔ R (value (inversePrefix S maps n) x) (value (inversePrefix S maps n) y)
  have d : ℒₛₑₜ-predicate[V] P := by
    have := inversePrefix_definable S maps
    unfold P
    definability
  apply naturalNumber_induction P d
  · intro x hx y hy
    have idAt {a : V} (ha : a ∈ S) : value (SetTheory.identity S) a = a := value_of_entry (kpair_mem_identity_iff.mpr ⟨ha,rfl⟩)
    simp only [inversePrefix_zero,idAt hx,idAt hy]
  · intro n hn ih x hx y hy
    rw [prefix_apply sys hn hx,prefix_apply sys hn hy]
    have inside {a : V} (ha : a ∈ S) := range_subset_of_mem_function (sys.function n hn) _ (value_mem_range (sys.function n hn) ha)
    exact (step n hn x hx y hy).trans (ih _ (inside hx) _ (inside hy))

/-- Stable values of the inverse prefixes, indexed by the model's ω. -/
@[expose] def InverseValue (S maps x y : V) : Prop :=
  ∃ n ∈ (ω : V), ∀ m ∈ (ω : V), n ⊆ m → value (inversePrefix S maps m) x = y

private theorem inverseValue_definable (S maps : V) : ℒₛₑₜ-relation[V] (InverseValue S maps) := by
  have := inversePrefix_definable S maps
  unfold InverseValue
  definability

theorem inverseValue_unique {S maps x y z : V} (a : InverseValue S maps x y) (b : InverseValue S maps x z) : y = z := by
  obtain ⟨i,hi,l⟩ := a
  obtain ⟨j,hj,r⟩ := b
  obtain ⟨m,hm,im,jm⟩ := common_time hi hj
  exact (l m hm im).symm.trans (r m hm jm)

theorem inverseValue_at {S maps : V} (sys : CarrierSystem S maps) {n x : V} (hn : n ∈ (ω : V)) (hx : x ∈ S)
    (fix : ∀ m ∈ (ω : V), n ⊆ m → value (znth maps m) x = x) :
    InverseValue S maps x (value (inversePrefix S maps n) x) := by
  refine ⟨n,hn,?_⟩
  have := inversePrefix_definable S maps
  apply naturalNumber_induction (fun m => n ⊆ m → value (inversePrefix S maps m) x = value (inversePrefix S maps n) x) (by definability)
  · intro before
    rw [subset_antisymm before (by simpa only [zero_def] using empty_subset n)]
  · intro m hm ih below
    rcases natural_below_successor hn hm below with eq | before
    · rw [eq]
    · rw [prefix_apply sys hm hx,fix m hm before]
      exact ih before

/-- The lower-rank inverse limit is an actual set function. Preservation
of equality and membership follows by reading both values at one prefix. -/
theorem inverse_limit_graph {D S maps : V} (below : D ⊆ S) (sys : CarrierSystem S maps)
    (fix : ∀ x ∈ D, ∃ n ∈ (ω : V), ∀ m ∈ (ω : V), n ⊆ m → value (znth maps m) x = x) :
    ∃ J ∈ S ^ D, (∀ x ∈ D, ∀ y, (⟨x,y⟩ₖ : V) ∈ J ↔ InverseValue S maps x y) ∧
      ∀ x ∈ D, ∀ y ∈ D, (x = y ↔ value J x = value J y) ∧ (x ∈ y ↔ value J x ∈ value J y) := by
  have total (x : V) (hx : x ∈ D) : ∃! y, InverseValue S maps x y := by
    obtain ⟨n,hn,fixed⟩ := fix x hx
    have atN := inverseValue_at sys hn (below _ hx) fixed
    exact ⟨_,atN,fun _ other => inverseValue_unique other atN⟩
  have bounded (x : V) (hx : x ∈ D) (y : V) (atY : InverseValue S maps x y) : y ∈ S := by
    obtain ⟨n,hn,reads⟩ := atY
    rw [← reads n hn (subset_refl n)]
    exact range_subset_of_mem_function (prefix_function sys n hn) _ (value_mem_range (prefix_function sys n hn) (below _ hx))
  obtain ⟨J,fn,reads⟩ := relation_graph_exists D S (InverseValue S maps) (inverseValue_definable S maps) total bounded
  refine ⟨J,fn,reads,fun x hx y hy => ?_⟩
  obtain ⟨i,hi,atX⟩ := (reads x hx _).mp (function_value_entry fn hx)
  obtain ⟨j,hj,atY⟩ := (reads y hy _).mp (function_value_entry fn hy)
  obtain ⟨m,hm,im,jm⟩ := common_time hi hj
  rw [← atX m hm im,← atY m hm jm]
  exact ⟨prefix_compares sys (R := Eq) (by definability) (fun n hn a ha b hb => (sys.compares n hn a ha b hb).1)
    m hm x (below _ hx) y (below _ hy),
    prefix_compares sys (R := fun a b : V => a ∈ b) (by definability) (fun n hn a ha b hb => (sys.compares n hn a ha b hb).2)
    m hm x (below _ hx) y (below _ hy)⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
