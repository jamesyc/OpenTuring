module
public import OpenTuring.SetTheory.Coding.OrdinalFormula
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingParameterCapture
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankGraphTransfer
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankHistoryNames

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.RankForcing
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem ordinalFormula ordinal_formula_eval)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defined mem_cumulativeLevel)
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Rank (level_in_level)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => Domain (fun x y : V => x ∈ y)

private theorem subset_in_rank (θ : Ordinal V) {x y : V} (hx : x ∈ cumulativeLevel θ.val) (sub : y ⊆ x) :
    y ∈ cumulativeLevel θ.val := by
  obtain ⟨δ,hδ,bound⟩ := (mem_cumulativeLevel θ).mp hx
  exact (mem_cumulativeLevel θ).mpr ⟨δ,hδ,subset_trans sub bound⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem rank_map_ordinal {B T : V} (bt : IsTransitive B) (tt : IsTransitive T) (j : Point B → Point T)
    (elem : ∀ {n : Nat} (φ : Formula n) v, φ.eval (domainMem B) v ↔ φ.eval (domainMem T) (j ∘ v)) (a : Point B) :
    IsOrdinal a.val ↔ IsOrdinal (j a).val := by
  have h := elem ordinalFormula ![a]
  have eq : j ∘ (![a] : Fin 1 → Point B) = ![j a] := by
    funext k
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rfl
  rw [eq] at h
  exact (ordinal_formula_eval bt.transitive a).symm.trans (h.trans (ordinal_formula_eval tt.transitive (j a)))

/-- A rank embedding between different successor-closed heights maps
each cumulative level to the level of the image ordinal. The old trace
formula applies uniformly to internally nonstandard heights. -/
theorem rank_map_level (b θ : Ordinal V) (bc : OpenTuring.SetTheory.Rank.SuccClosed b)
    (j : Point (cumulativeLevel b.val) → Point (cumulativeLevel θ.val))
    (elem : ∀ {n : Nat} (φ : Formula n) v, φ.eval (domainMem (cumulativeLevel b.val)) v ↔
      φ.eval (domainMem (cumulativeLevel θ.val)) (j ∘ v)) (α : Ordinal V) (ab : α < b) :
    (j ⟨cumulativeLevel α.val,level_in_level b ab⟩).val =
      cumulativeLevel (j ⟨α.val,OpenTuring.SetTheory.Rank.ordinal_subset_level b _ ab⟩).val := by
  let h := α.succ
  have hb : h < b := bc α ab
  let W := cumulativeLevel h.val
  let g := functionGraphOver h.val cumulativeLevel cumulativeLevel_defined
  have spec (i z : V) : (⟨i,z⟩ₖ : V) ∈ g ↔ i ∈ h.val ∧ z = cumulativeLevel i := functionGraphOver_apply _ _ _ _ _
  have gf : g ∈ W ^ h.val := functionGraphOver_function _ _ _ _ (fun _ hi => level_in_level h hi)
  let hp : Point (cumulativeLevel b.val) := ⟨h.val,OpenTuring.SetTheory.Rank.ordinal_subset_level b _ hb⟩
  let wp : Point (cumulativeLevel b.val) := ⟨W,level_in_level b hb⟩
  let gp : Point (cumulativeLevel b.val) := ⟨g,subset_in_rank b (product_in_limit b bc hp.property wp.property) (subset_prod_of_mem_function gf)⟩
  let ip : Point (cumulativeLevel b.val) := ⟨α.val,OpenTuring.SetTheory.Rank.ordinal_subset_level b _ ab⟩
  let lp : Point (cumulativeLevel b.val) := ⟨cumulativeLevel α.val,level_in_level b ab⟩
  have trace : StageTrace g h.val W := by
    refine ⟨fun i hi => ⟨_,level_in_level h hi,(spec _ _).mpr ⟨hi,rfl⟩⟩,fun i hi A _ hit z => ?_⟩
    have read : z ∈ cumulativeLevel i ↔ ∃ k ∈ i, z ⊆ cumulativeLevel k := mem_cumulativeLevel (h.ordinal.of_mem hi).toOrdinal
    rw [((spec _ _).mp hit).2,read]
    constructor
    · rintro ⟨k,hk,sub⟩
      have kh := h.ordinal.toIsTransitive.transitive i hi k hk
      exact ⟨k,hk,_,level_in_level h kh,(spec _ _).mpr ⟨kh,rfl⟩,sub⟩
    · rintro ⟨k,hk,B,_,atB,sub⟩
      exact ⟨k,hk,((spec _ _).mp atB).2 ▸ sub⟩
  have src := (trace_eval (OpenTuring.SetTheory.Rank.level_transitive b) gp hp wp
    (fun x hx _ sub => subset_in_rank b ((OpenTuring.SetTheory.Rank.level_transitive b).transitive _ wp.property _ hx) sub)).mpr trace
  have moved := (elem _ ![gp,hp,wp]).mp src
  rw [Matrix.fun_eq_vec_three (j ∘ ![gp,hp,wp])] at moved
  have image := (trace_eval (OpenTuring.SetTheory.Rank.level_transitive θ) (j gp) (j hp) (j wp)
    (fun x hx _ sub => subset_in_rank θ ((OpenTuring.SetTheory.Rank.level_transitive θ).transitive _ (j wp).property _ hx) sub)).mp moved
  have ord := (rank_map_ordinal (OpenTuring.SetTheory.Rank.level_transitive b) (OpenTuring.SetTheory.Rank.level_transitive θ) j elem hp).mp h.ordinal
  have member (u v : Point (cumulativeLevel b.val)) : u.val ∈ v.val ↔ (j u).val ∈ (j v).val := elem (.mem 0 1 : OpenTuring.FirstOrder.MembershipFragment.Formula 2) ![u,v]
  exact trace_correct ord.toOrdinal image _ ((member ip hp).mp α.lt_succ) _ ((member lp wp).mp (level_in_level h α.lt_succ))
    (elementarity_edge (OpenTuring.SetTheory.Rank.level_transitive b) (OpenTuring.SetTheory.Rank.level_transitive θ) j elem gp ip lp ((spec _ _).mpr ⟨α.lt_succ,rfl⟩))

/-- The limit property of a captured ordinal reflects even when the
ordinal belongs to a bounded rank segment. -/
theorem reflected_ordinal_closed {B T : V} (bt : IsTransitive B) (tt : IsTransitive T)
    (j : Point B → Point T)
    (elem : ∀ {n : Nat} (φ : Formula n) v, φ.eval (domainMem B) v ↔ φ.eval (domainMem T) (j ∘ v))
    (a : Point B) (o : IsOrdinal a.val) (t : IsOrdinal (j a).val)
    (cl : OpenTuring.SetTheory.Rank.SuccClosed t.toOrdinal) : OpenTuring.SetTheory.Rank.SuccClosed o.toOrdinal := by
  let expr : Formula 1 := .universal (.imp (.mem 0 1) (.ex ((.mem 0 2 : Formula 3).conjunction (.mem 1 0))))
  have read {D : V} (tr : IsTransitive D) (k : Point D) :
      expr.eval (domainMem D) ![k] ↔ ∀ i ∈ k.val, ∃ q ∈ k.val, i ∈ q := by
    simp only [expr,Formula.eval_universal,Formula.eval,Formula.eval_conjunction]
    change (∀ i : Point D, i.val ∈ k.val → ∃ q : Point D, q.val ∈ k.val ∧ i.val ∈ q.val) ↔ _
    exact ⟨fun law i hi => by
      obtain ⟨q,hq,h⟩ := law ⟨i,tr.transitive _ k.property _ hi⟩ hi
      exact ⟨q.val,hq,h⟩,fun law i hi => by
      obtain ⟨q,hq,h⟩ := law i.val hi
      exact ⟨⟨q,tr.transitive _ k.property _ hq⟩,hq,h⟩⟩
  have target := (read tt (j a)).mpr (fun i hi => ⟨SetTheory.succ i,cl (t.of_mem hi).toOrdinal hi,mem_succ_self i⟩)
  have vector : j ∘ (![a] : Fin 1 → Point B) = ![j a] := by
    funext k
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rfl
  have source := (read bt a).mp ((elem expr ![a]).mpr (vector.symm ▸ target))
  intro i hi
  obtain ⟨q,hq,h⟩ := source i.val hi
  exact lt_of_le_of_lt (Ordinal.subset_succ_iff.mpr (show i < (o.of_mem hq).toOrdinal from h))
    (show (o.of_mem hq).toOrdinal < o.toOrdinal from hq)

end OpenTuring.SetTheory.Forcing.RankForcing
