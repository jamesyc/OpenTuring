module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.ResidualColumns
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.SupportNames

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The name at a mixed row combines the selected names using the
restriction from the forcing at that row to the fixed prefix. -/
@[expose] noncomputable def residualName (steps orders cuts widths ranks a D i : V) : V :=
  let P := limitPoset steps cuts i
  let o := limitOrder steps orders cuts i
  let A := rankLevyName P o (topThread i) (value widths i) (value ranks i)
  conditionalUnion P o (limitPoset steps cuts a) (limitOrder steps orders cuts a)
    (restrictionGraph P a) (topThread a) A (residualColumn (topThread a) D i)

private theorem residualName_definable (steps orders cuts widths ranks a D : V) :
    ℒₛₑₜ-function₁[V] (residualName steps orders cuts widths ranks a D) := by
  letI : ℒₛₑₜ-function₃[V] limitPoset := limitPoset_defines.to_definable
  letI : ℒₛₑₜ-function₄[V] limitOrder := limitOrder_defines.to_definable
  let index (e : Fin 1 → V) := e 0
  let P (e : Fin 1 → V) := limitPoset steps cuts (index e)
  let o (e : Fin 1 → V) := limitOrder steps orders cuts (index e)
  have dP : (ℒₛₑₜ).DefinableFunction P :=
    DefinableFunction₃.comp (DefinableFunction.const steps) (DefinableFunction.const cuts) (DefinableFunction.projection 0)
  have do' : (ℒₛₑₜ).DefinableFunction o :=
    DefinableFunction₄.comp (DefinableFunction.const steps) (DefinableFunction.const orders)
      (DefinableFunction.const cuts) (DefinableFunction.projection 0)
  let q : Fin 5 → (Fin 1 → V) → V :=
    ![P,o,(fun e => topThread (index e)),(fun e => value widths (index e)),(fun e => value ranks (index e))]
  have dq (k : Fin 5) : (ℒₛₑₜ).DefinableFunction (q k) := by
    fin_cases k <;> dsimp [q]
    · exact dP
    · exact do'
    · change (ℒₛₑₜ).DefinableFunction (fun e : Fin 1 → V => topThread (e 0))
      unfold topThread
      definability
    · change (ℒₛₑₜ).DefinableFunction (fun e : Fin 1 → V => value widths (e 0))
      definability
    · change (ℒₛₑₜ).DefinableFunction (fun e : Fin 1 → V => value ranks (e 0))
      definability
  have rankDef : (ℒₛₑₜ).DefinableFunction
      (fun e : Fin 5 → V => rankLevyName (e 0) (e 1) (e 2) (e 3) (e 4)) := rankLevyName_defines.to_definable
  have dA := DefinableFunction.substitution (f := q) rankDef dq
  let args : Fin 8 → (Fin 1 → V) → V :=
    ![P,o,(fun _ => limitPoset steps cuts a),(fun _ => limitOrder steps orders cuts a),
      (fun e => restrictionGraph (P e) a),(fun _ => topThread a),
      (fun e => rankLevyName (P e) (o e) (topThread (index e)) (value widths (index e)) (value ranks (index e))),
      (fun e => residualColumn (topThread a) D (index e))]
  have dargs (k : Fin 8) : (ℒₛₑₜ).DefinableFunction (args k) := by
    fin_cases k <;> dsimp [args]
    · exact dP
    · exact do'
    · exact DefinableFunction.const _
    · exact DefinableFunction.const _
    · exact DefinableFunction₂.comp (hF := restrictionGraph_definable) dP (DefinableFunction.const a)
    · exact DefinableFunction.const _
    · exact dA
    · exact DefinableFunction₁.comp (hF := residualColumn_definable (topThread a) D) (DefinableFunction.projection 0)
  have mixDef : (ℒₛₑₜ).DefinableFunction
      (fun e : Fin 8 → V => conditionalUnion (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7)) :=
    conditionalUnion_defines.to_definable
  exact DefinableFunction.substitution (f := args) mixDef dargs

variable [Countable V] {steps orders cuts widths ranks D guard s family : V}

local notation "P[" i "]" => limitPoset steps cuts i
local notation "R[" i "]" => limitOrder steps orders cuts i

set_option maxHeartbeats 400000 in
/-- Build one ground function with the guard as prefix and the mixed
names above it. The possible supports at a later direct cut are
bounded in the ground, even when the chosen sequence is new. -/
theorem residual_thread (a b α : Ordinal V) (ab : a ≤ b)
    (base : OrderLaws (P[a.val]) (R[a.val]) (topThread a.val)) (guardIn : guard ∈ P[a.val])
    (sub : D ⊆ (P[b.val]) ×ˢ (P[a.val]))
    (entry : ∀ p q : V, (⟨p,q⟩ₖ : V) ∈ D ↔ p ∈ P[b.val] ∧ q ∈ P[a.val] ∧ Refines (R[a.val]) q guard ∧
      ForcesBelow (P[a.val]) (R[a.val]) q (.mem 0 1 : Formula 2) ![checkName (topThread a.val) p,family])
    (named : ∀ H : GroundGeneric (P[a.val]) (Refines (R[a.val])), H.holds guard →
      letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
      let N := genericNameModel base.2.1 H base.1
      let f := check base.2.1 H base.1 (topThread a.val)
      N.val s ∈ f (P[b.val]) ^ f α.val ∧ N.val family = range (N.val s))
    (small : ∀ c ∈ cuts, IsOrdinal c → c ⊆ b.val → ¬ c ⊆ a.val →
      Inaccessible c ∧ α.val ∈ c ∧ P[a.val] ∈ cumulativeLevel c) :
    ∃ g : V, Seq g ∧ domain g = b.val ∧ g ↾ a.val = guard ∧
      (∀ i ∈ b.val, i ∉ a.val → value g i = residualName steps orders cuts widths ranks a.val D i) ∧ Support cuts b.val g := by
  let step := residualName steps orders cuts widths ranks a.val D
  let d := residualName_definable steps orders cuts widths ranks a.val D
  let raw := functionGraphOver b.val step d
  have rawFn : raw ∈ range raw ^ b.val := functionGraphOver_function _ _ _ _ fun i hi =>
    mem_range_of_kpair_mem ((functionGraphOver_apply b.val step d i _).mpr ⟨hi,rfl⟩)
  have guardThread := mem_limit.mp guardIn
  let g := splice raw guard a.val
  have fn := splice_function rawFn guardThread.function ab
  letI : IsFunction g := IsFunction.of_mem fn
  letI : IsFunction guard := guardThread.fn
  have agree : g ↾ a.val = guard := (splice_restrict (subset_refl a.val)).trans
    (IsFunction.restrict_eq_self guard a.val (subset_of_eq guardThread.length))
  have tail (i : V) (hi : i ∈ b.val) (late : i ∉ a.val) : value g i = step i :=
    value_of_entry ((splice_edge raw guard a.val i (step i)).mpr
      (.inr ⟨(functionGraphOver_apply b.val step d i _).mpr ⟨hi,rfl⟩,late⟩))
  refine ⟨g,⟨inferInstance,b.val,domain_eq_of_mem_function fn,b.ordinal⟩,domain_eq_of_mem_function fn,agree,tail,?_⟩
  intro c hc oc cb
  by_cases ca : c ⊆ a.val
  · obtain ⟨v,hv,quiet⟩ := guardThread.support c hc oc ca
    refine ⟨v,hv,fun i hi late => ?_⟩
    rw [← ClosedChoice.restricted_value fn ab (ca i hi),agree]
    exact quiet i hi late
  · let cut := oc.toOrdinal
    obtain ⟨big,short,smallQ⟩ := small c hc oc cb ca
    obtain ⟨labels,lf,label⟩ := direct_support_graph (steps := steps) cut b hc cb
    obtain ⟨v,hv,uniform⟩ := small_forcing_bounds_labelled_sequence base.2.1 base.1 base.2.2.1 base.2.2.2
      α cut short big smallQ lf s
    let k := (oc.of_mem hv).toOrdinal
    have ac : a < cut := lt_of_not_ge ca
    have below : max a k < cut := max_lt_iff.mpr ⟨ac,hv⟩
    refine ⟨(max a k).val,below,fun i hi late => ?_⟩
    have ia : i ∉ a.val := fun early => late ((le_max_left a k) i early)
    have iv : i ∉ v := fun early => late ((le_max_right a k) i early)
    rw [tail i (cb i hi) ia]
    apply mem_ext_iff.mpr
    intro z
    refine ⟨fun hz => ?_,fun hz => (not_mem_empty hz).elim⟩
    let I := (b.ordinal.of_mem (cb i hi)).toOrdinal
    have ai : a ≤ I := le_of_not_gt ia
    let π := restrictionGraph (P[i]) a.val
    have typed : π ∈ P[a.val] ^ P[i] :=
      restrictionGraph_function (steps := steps) (cuts := cuts) (a := a) (height := I) ai
    let A := rankLevyName (P[i]) (R[i]) (topThread i) (value widths i) (value ranks i)
    let C := residualColumn (topThread a.val) D i
    change z ∈ conditionalUnion (P[i]) (R[i]) (P[a.val]) (R[a.val]) π (topThread a.val) A C at hz
    obtain ⟨child,_,t,ht,_,B,_,select,u,_,edge,_⟩ :=
      (conditionalUnion_entry (P[i]) (R[i]) (P[a.val]) (R[a.val]) π (topThread a.val) A C z).mp hz
    have qt : value π t ∈ P[a.val] := (mem_of_mem_functions typed (function_value_entry typed ht)).2
    obtain ⟨H,gt⟩ := ground_generic_exists qt base.1 base.2.1
    have chosen := (generic_below_truth base.2.1 base.1 H (.mem 0 1 : Formula 2)
      ![checkName (topThread a.val) B,C]).mpr ⟨value π t,gt,select⟩
    let f := check base.2.1 H base.1 (topThread a.val)
    obtain ⟨gGuard,p,hp,inFamily,eq⟩ := (residualColumn_reads base.2.1 base.1 sub entry guardIn H i (f B)).mp chosen
    obtain ⟨seqType,rangeEq⟩ := named H gGuard
    have inRange := rangeEq ▸ inFamily
    have pBound := uniform H seqType p hp inRange
    have quiet := label p hp i hi (fun early => iv ((oc.of_mem hv).toIsTransitive.transitive _ pBound _ early))
    have same : B = value p i := check_injective base.2.1 H base.1 base.2.2.1 base.2.2.2 eq
    exact (not_mem_empty (same.trans quiet ▸ edge)).elim

end OpenTuring.SetTheory.Forcing.Iteration
