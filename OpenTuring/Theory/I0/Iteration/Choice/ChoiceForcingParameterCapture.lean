module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingRankCapture

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.SetAssignments (PreservesSatisfaction at_iff_mem_kpair)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.Graphs (pair_components_in)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RankStatement OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => Domain (fun x y : V => x ∈ y)

private theorem split_captured_pair {B T e a x y : V} (bt : IsTransitive B) (tt : IsTransitive T)
    (fn : e ∈ T ^ B) (pres : PreservesSatisfaction B T e) (ha : a ∈ B)
    (shape : value e a = (⟨x,y⟩ₖ : V)) :
    (∃ b ∈ B, value e b = x) ∧ (∃ c ∈ B, value e c = y) := by
  let f (b : Point B) : Point T := ⟨value e b.val,(mem_of_mem_functions fn (function_value_entry fn b.property)).2⟩
  have elem {n : Nat} (φ : Formula n) (v : Fin n → Point B) :=
    formula_eval_of_coded_map pres φ v (f ∘ v) (fun i => (at_iff_mem_kpair _ _ _).mpr (function_value_entry fn (v i).property))
  let p : Point B := ⟨a,ha⟩
  have imageIn : value e a ∈ T := (f p).property
  have parts := pair_components_in tt (shape ▸ imageIn)
  let left : Point T := ⟨x,parts.1⟩
  let right : Point T := ⟨y,parts.2⟩
  let body : Formula 3 := OpenTuring.FirstOrder.MembershipFragment.rename orderedPairFormula ![2,1,0]
  have unpack {D : V} (tr : IsTransitive D) (v : Fin 1 → Point D) (l r : Point D) :
      body.eval (domainMem D) (Fin.cases r (Fin.cases l v)) ↔ (v 0).val = (⟨l.val,r.val⟩ₖ : V) := by
    rw [OpenTuring.FirstOrder.MembershipFragment.rename_eval,Matrix.fun_eq_vec_three (Fin.cases r (Fin.cases l v) ∘ (![2,1,0] : Fin 3 → Fin 3))]
    exact orderedPairFormula_eval tr _ _ _
  have seen : (Formula.ex (.ex body)).eval (domainMem T) (f ∘ ![p]) :=
    ⟨left,right,(unpack tt _ _ _).mpr shape⟩
  obtain ⟨b,c,h⟩ := (elem (.ex (.ex body)) ![p]).mpr seen
  have source := (unpack bt _ _ _).mp h
  have target := (elem orderedPairFormula ![p,b,c]).mp ((orderedPairFormula_eval bt _ _ _).mpr source)
  rw [Matrix.fun_eq_vec_three (f ∘ ![p,b,c])] at target
  have both := (orderedPairFormula_eval tt _ _ _).mp target
  exact ⟨⟨b.val,b.property,(kpair_inj (both.symm.trans shape)).1⟩,
    ⟨c.val,c.property,(kpair_inj (both.symm.trans shape)).2⟩⟩

/-- One capture suffices for any finite collection of rank parameters,
including the name pool, forcing order, state-space name and rule name. -/
theorem finite_rank_capture {cut κ : V} (θ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed θ)
    (capture : ∀ A ∈ cumulativeLevel θ.val, CapturesRank cut κ θ.val A)
    (anchor : V) (inside : anchor ∈ cumulativeLevel θ.val)
    (params : List V) (fits : ∀ x ∈ params, x ∈ cumulativeLevel θ.val) :
    ∃ b μ e : V, IsOrdinal b ∧ IsOrdinal μ ∧ cut ∈ μ ∧ μ ∈ b ∧ b ∈ κ ∧
      e ∈ cumulativeLevel θ.val ^ cumulativeLevel b ∧ PreservesSatisfaction (cumulativeLevel b) (cumulativeLevel θ.val) e ∧
      value e μ = κ ∧ (∀ y ∈ cumulativeLevel μ, value e y = y) ∧
      ∀ x ∈ params, ∃ a ∈ cumulativeLevel b, value e a = x := by
  let pack (xs : List V) := xs.foldr (fun x y => (⟨x,y⟩ₖ : V)) anchor
  have bounded : pack params ∈ cumulativeLevel θ.val := by
    induction params with
    | nil => exact inside
    | cons x xs ih =>
      exact RelativeHierarchy.pair_at_limit θ closed (fits x (by simp)) (ih (fun y hy => fits y (by simp [hy])))
  obtain ⟨b,μ,e,a,bo,mo,low,mb,bk,fn,pres,moves,fixed,ha,mapped⟩ := capture _ bounded
  refine ⟨b,μ,e,bo,mo,low,mb,bk,fn,pres,moves,fixed,?_⟩
  clear fits bounded
  induction params generalizing a with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨left,tail⟩ := split_captured_pair (OpenTuring.SetTheory.Rank.level_transitive bo.toOrdinal) (OpenTuring.SetTheory.Rank.level_transitive θ) fn pres ha
      (show value e a = (⟨x,pack xs⟩ₖ : V) from mapped)
    obtain ⟨d,hd,eq⟩ := tail
    intro z hz
    rcases List.mem_cons.mp hz with rfl | mem
    · exact left
    · exact ih d hd eq z mem

/-- Successor closure of the target height reflects to the source.
At a successor stage the largest level has no parent within the stage. -/
theorem reflected_height_closed (b θ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed θ)
    {e : V} (pres : PreservesSatisfaction (cumulativeLevel b.val) (cumulativeLevel θ.val) e) :
    OpenTuring.SetTheory.Rank.SuccClosed b := by
  rcases OpenTuring.SetTheory.Rank.succ_or_closed b with ⟨β,rfl⟩ | good
  · let φ : Formula 0 := .universal (.ex (.mem 1 0))
    have target : φ.eval (domainMem (cumulativeLevel θ.val)) Fin.elim0 := by
      simp only [φ,Formula.eval_universal,Formula.eval]
      change ∀ x : Point (cumulativeLevel θ.val), ∃ y : Point (cumulativeLevel θ.val), x.val ∈ y.val
      intro x
      obtain ⟨α,hα,sub⟩ := (OpenTuring.SetTheory.Rank.mem_cumulativeLevel θ).mp x.property
      let δ := (θ.ordinal.of_mem hα).toOrdinal
      exact ⟨⟨_,OpenTuring.SetTheory.Rank.level_in_level θ (closed δ hα)⟩,(congrArg (fun D : V => x.val ∈ D) (OpenTuring.SetTheory.Rank.level_succ δ)).mpr (mem_power_iff.mpr sub)⟩
    have source := (formula_eval_of_coded_map pres φ Fin.elim0 Fin.elim0 (fun i => i.elim0)).mpr target
    simp only [φ,Formula.eval_universal,Formula.eval] at source
    change ∀ x : Point (cumulativeLevel β.succ.val), ∃ y : Point (cumulativeLevel β.succ.val), x.val ∈ y.val at source
    obtain ⟨y,hy⟩ := source ⟨cumulativeLevel β.val,OpenTuring.SetTheory.Rank.level_in_level β.succ β.lt_succ⟩
    have yin : y.val ∈ cumulativeLevel β.succ.val := y.property
    have sub := mem_power_iff.mp ((congrArg (fun D : V => y.val ∈ D) (OpenTuring.SetTheory.Rank.level_succ β)).mp yin)
    exact (mem_irrefl _ (sub _ hy)).elim
  · exact good

end OpenTuring.Theory.I0.Iteration
