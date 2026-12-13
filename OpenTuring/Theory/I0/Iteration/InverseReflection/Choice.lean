module
public import OpenTuring.SetTheory.Recursion.FoundationSequences
public import OpenTuring.Theory.I0.Iteration.Limit.DiagonalLowerGraph
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Condition
public import OpenTuring.Theory.I0.Iteration.InverseReflection.OrbitShift
public import OpenTuring.Theory.I0.Iteration.InverseReflection.PeakAction
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Theta
public import OpenTuring.Theory.I0.Iteration.Limit.LimitOrbitTransfer

public section


open OpenTuring.SetTheory.Recursion (seq_function_into)

open OpenTuring.SetTheory.Classes (RelativeConstructible base_in_class class_mem stages_subset stages_transitive)

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevelDef cumulativeLevel_defines)
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.RelativeHierarchy OpenTuring.FirstOrder.MembershipFragment OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def shortBadDef : SetTheorySemisentence 2 :=
  “H γ. ∃ δ ∈ H, !IsOrdinal.dfn δ ∧ γ ∈ δ ∧
    (∀ a ∈ δ, ∃ b ∈ δ, !succ.dfn b a) ∧
    ∃ W C r, !cumulativeLevelDef W δ ∧ !power.dfn C W ∧ ¬!solvesTableDef W C γ r”

private theorem shortBad_eval (H γ : V) : shortBadDef.Evalb ![H,γ] ↔
    ∃ δ : Ordinal V, δ.val ∈ H ∧ γ ∈ δ.val ∧ OpenTuring.SetTheory.Rank.SuccClosed δ ∧
      ∃ r, ¬SolvesTable (cumulativeLevel δ.val) (℘ (cumulativeLevel δ.val)) γ r := by
  simp [shortBadDef,IsOrdinal.defined.iff,succ.defined.iff,cumulativeLevel_defines.iff,power.defined.iff,
    solvesTable_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,-Subtype.exists]
  constructor
  · rintro ⟨d,inH,ord,γd,cl,r,bad⟩
    exact ⟨ord.toOrdinal,inH,γd,fun a ha => cl a.val ha,r,bad⟩
  · rintro ⟨d,inH,γd,cl,r,bad⟩
    exact ⟨d.val,inH,d.ordinal,γd,fun a ha => cl (d.ordinal.of_mem ha).toOrdinal ha,r,bad⟩

@[expose] def rankClosedDef : SetTheorySemisentence 1 :=
  “H. ∀ a ∈ H, ∃ b ∈ H, !succ.dfn b a”

theorem rankClosed_eval (h : Ordinal V) :
    rankClosedDef.Evalb ![h.val] ↔ OpenTuring.SetTheory.Rank.SuccClosed h := by
  simp [rankClosedDef,OpenTuring.SetTheory.Rank.SuccClosed,succ.defined.iff,Matrix.comp_vecCons',Function.comp_def,
    Matrix.vec_single_eq_const]
  exact ⟨fun a i hi => a i.val hi,fun a i hi => a (h.ordinal.of_mem hi).toOrdinal hi⟩

set_option maxHeartbeats 1800000 in
/-- Promote the short rank choice at a length below the first critical
point to the constructible carrier. The only use of compactness is to
give full reserve stages with the original named peak action. -/
theorem _root_.OpenTuring.Theory.I0.Iteration.Witness.history_choice_from_reserves [Countable V]
    {height κ W X U seed : V} (w : Witness height κ W X U seed)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    let P := ConstructiblePoint X
    let C := basePoint X
    let H : P := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
    let K : P := ⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩
    OpenTuring.SetTheory.Choice.PointedDC P →
    ∀ (s γ β : P), s ∈ C → ClassOrbit H K s w.classMap → Seq s → lh s = (ω : P) →
      γ ∈ β → (ω : P) ∈ β → β ∈ K →
      (∀ δ : Ordinal P, δ.val ∈ H → γ ∈ δ.val → OpenTuring.SetTheory.Rank.SuccClosed δ →
        OrdinalChoice.HistoryChoiceOn γ (℘ (cumulativeLevel δ.val))) →
      OrdinalChoice.HistoryChoiceOn γ C := by
  classical
  letI := class_zf X
  let P := ConstructiblePoint X
  let C := basePoint X
  let H : P := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
  let K : P := ⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩
  dsimp only
  intro dc s γ β sC orbit seq len γβ ωβ βκ short
  let J := w.classMap
  let R := cumulativeLevel H
  let h := orbit.heightOrdinal.toOrdinal
  have hEq : h.val = H := rfl
  have rankFacts := w.source_orbit_levels
  have rVal : R.val = W := (congrArg Subtype.val rankFacts.1).trans w.lowerPoint_val
  have power : C = ℘ R := rankFacts.2.symm.trans (OpenTuring.SetTheory.Rank.level_succ h)
  have trX : IsTransitive X := by
    rw [w.carrier]
    exact OpenTuring.SetTheory.Rank.level_transitive w.heightOrdinal.toOrdinal.succ
  have trC : IsTransitive C := (TransitiveClass.transitive_iff C).mpr trX
  have hclosed : OpenTuring.SetTheory.Rank.SuccClosed h := by
    intro i hi
    change (SetTheory.succ i.val).val ∈ H.val
    rw [TransitiveClass.succ_val]
    exact closed ((TransitiveClass.ordinal_iff i.val).mp i.ordinal).toOrdinal hi
  have nat : (ω : P) ⊆ R := by
    intro i hi
    have old : i.val ∈ (ω : V) := ((TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem)) ▸ (show i.val ∈ (ω : P).val from hi)
    change i.val ∈ R.val
    rw [rVal,w.lowerLevel]
    exact w.naturals_below_height i.val old
  have ωC : (ω : P) ∈ C := power.symm ▸ mem_power_iff.mpr nat
  have kβ : β.val ∈ κ := βκ
  have γκ : γ.val ∈ κ := w.criticalOrdinal.toIsTransitive.transitive _ kβ _ γβ
  have γH : γ ∈ H := orbit.heightOrdinal.toIsTransitive.transitive _ orbit.below _ γκ
  have γOrd : IsOrdinal γ := orbit.heightOrdinal.of_mem γH
  let length := γOrd.toOrdinal
  have fits : γ ⊆ R := subset_trans (orbit.heightOrdinal.toIsTransitive.transitive _ γH) (OpenTuring.SetTheory.Rank.ordinal_subset_level h)
  change OrdinalChoice.HistoryChoiceOn γ C
  rw [power]
  apply (history_choice_iff_bounded_tables h length hclosed fits).mpr
  intro r _
  by_contra fails
  have fail : ¬SolvesTable (⋃ˢ C) C γ r := by
    rw [power,RelativeSetOperations.union_power]
    exact fails
  obtain ⟨θ,_,least,_,θLimit,_,_,_,_⟩ := w.theta_and_restrictions closed
  obtain ⟨a₀,aθ,first,aFixed,_⟩ := w.least_bad_stage_fixed closed γ θ r γκ least fail
  let a := SetTheory.succ a₀
  have aOrd := first.1.1
  have aθ' : a ∈ θ := by
    change a.val ∈ θ.val
    rw [TransitiveClass.succ_val]
    exact θLimit ((TransitiveClass.ordinal_iff a₀).mp aOrd).toOrdinal aθ
  have nonzero : a ≠ ∅ := by
    intro eq
    have member : a₀ ∈ a := mem_succ_self a₀
    exact not_mem_empty (eq ▸ member)
  have fixed : J a = a := by
    have image : J (SetTheory.succ a₀) = SetTheory.succ (J a₀) :=
      SetTheoryMap.preservesFunction w.classMap_elementary succ.defined ![a₀]
    exact image.trans (congrArg SetTheory.succ aFixed)
  have badA : BadIndex C γ a := by
    let d := aOrd.toOrdinal
    have before := stages_subset C (show d ≤ d.succ from d.lt_succ.le)
    obtain ⟨_,wIn,cIn,gIn,r,hr,failure⟩ := first.1
    exact ⟨d.succ.ordinal,before _ wIn,before _ cIn,before _ gIn,r,before _ hr,failure⟩
  have extent (t : P) (tH : t ∈ H) : t ⊆ J t := by
    have tOrd := (TransitiveClass.ordinal_iff t).mp (orbit.heightOrdinal.of_mem tH)
    have jOrd : IsOrdinal (J t) := (SetTheoryMap.relation w.classMap_elementary IsOrdinal.defined ![t]).mp
      (orbit.heightOrdinal.of_mem tH)
    exact (TransitiveClass.subset_iff t (J t)).mpr
      (w.ordinal_le_image tOrd.toOrdinal ((TransitiveClass.ordinal_iff _).mp jOrd).toOrdinal (w.classMap_at t))
  let par := peakNames R C H K s
  obtain ⟨M,str,inh,e,zf,levels,p,g,countable,elementary,record,guard,full⟩ :=
    w.full_reserve_extension closed peakActionTest dc θ a par least aθ' nonzero fixed (fun hh pp kk rr computes => by
      have tr := stages_transitive C (least.1.of_mem rr.2.2.2.1).toOrdinal
      exact (peakActionTest_eval hh pp kk R C H K s).mpr
        (peak_action_from_orbit w.classMap_elementary orbit hclosed seq len rfl power tr rr.2.2.2.2.1
          rr.2.2.2.2.2.1 rr.2.2.2.2.2.2.1 computes extent))
  letI : Countable M := countable (inferInstance : Countable P)
  have acrossOne (φ : SetTheorySemisentence 1) (x : P) : φ.Evalb ![x] ↔ φ.Evalb ![e x] := by
    have env : e ∘ (![x] : Fin 1 → P) = ![e x] := by funext i; fin_cases i; rfl
    simpa only [env] using firstOrder_across e elementary φ ![x]
  have acrossTwo (φ : SetTheorySemisentence 2) (x y : P) : φ.Evalb ![x,y] ↔ φ.Evalb ![e x,e y] := by
    have env : e ∘ (![x,y] : Fin 2 → P) = ![e x,e y] := by funext i; fin_cases i <;> rfl
    simpa only [env] using firstOrder_across e elementary φ ![x,y]
  have acrossThree (φ : SetTheorySemisentence 3) (x y z : P) :
      φ.Evalb ![x,y,z] ↔ φ.Evalb ![e x,e y,e z] := by
    have env : e ∘ (![x,y,z] : Fin 3 → P) = ![e x,e y,e z] := by funext i; fin_cases i <;> rfl
    simpa only [env] using firstOrder_across e elementary φ ![x,y,z]
  have eMem (x y : P) : x ∈ y ↔ e x ∈ e y :=
    elementary (.mem 0 1 : Formula 2) ![x,y]
  have eOrdinal (x : P) (ox : IsOrdinal x) : IsOrdinal (e x) :=
    (IsOrdinal.defined.iff ![e x]).mp
      ((acrossOne IsOrdinal.dfn x).mp ((IsOrdinal.defined.iff ![x]).mpr ox))
  have pack : e par = peakNames (e R) (e C) (e H) (e K) (e s) := by
    have pair (x y : P) : e (⟨x,y⟩ₖ : P) = ⟨e x,e y⟩ₖ :=
      (kpair.defined.iff ![e (⟨x,y⟩ₖ : P),e x,e y]).mp
        ((acrossThree kpair.dfn (⟨x,y⟩ₖ : P) x y).mp ((kpair.defined.iff _).mpr rfl))
    simp only [par,peakNames,pair]
  rw [pack] at guard
  obtain ⟨peak,action⟩ := (peakActionTest_eval levels p g (e R) (e C) (e H) (e K) (e s)).mp guard
  have ord : IsOrdinal (e H) := eOrdinal H orbit.heightOrdinal
  let mh := ord.toOrdinal
  have hcl : OpenTuring.SetTheory.Rank.SuccClosed mh := (rankClosed_eval mh).mp
    ((acrossOne rankClosedDef H).mp ((rankClosed_eval h).mpr hclosed))
  have rank : e R = cumulativeLevel (e H) :=
    (cumulativeLevel_defines.iff ![e R,e H]).mp
      ((acrossTwo cumulativeLevelDef R H).mp ((cumulativeLevel_defines.iff ![R,H]).mpr rfl))
  have powerM : e C = ℘ (e R) :=
    (SetTheory.power.defined.iff ![e C,e R]).mp
      ((acrossTwo SetTheory.power.dfn C R).mp ((SetTheory.power.defined.iff ![C,R]).mpr power))
  have ωeq : e (ω : P) = (ω : M) :=
    (ω.defined.iff ![e (ω : P)]).mp
      ((acrossOne isω (ω : P)).mp ((ω.defined.iff ![(ω : P)]).mpr rfl))
  have natM : (ω : M) ⊆ e R := by
    have q := (Subset.defined_isSubsetOf.iff ![e (ω : P),e R]).mp
      ((acrossTwo isSubsetOf (ω : P) R).mp ((Subset.defined_isSubsetOf.iff ![(ω : P),R]).mpr nat))
    rwa [ωeq] at q
  have ωCM : (ω : M) ∈ e C := ωeq ▸ (eMem (ω : P) C).mp ωC
  have ordΘ : IsOrdinal (e θ) := eOrdinal θ least.1
  have stageC : IsTransitive (e C) := (IsTransitive.defined.iff ![e C]).mp
    ((acrossOne IsTransitive.dfn C).mp ((IsTransitive.defined.iff ![C]).mpr trC))
  have dcM : OpenTuring.SetTheory.Choice.PointedDC M := by
    have law := elementary (lower OpenTuring.SetTheory.Choice.pointedSentence id Empty.elim) (![] : Fin 0 → P)
    rw [show e ∘ (![] : Fin 0 → P) = ![] from Subsingleton.elim _ _] at law
    exact (OpenTuring.SetTheory.Choice.models_iff_pointed (V := M)).mp
      ((closed_eval (V := M) OpenTuring.SetTheory.Choice.pointedSentence).mp (law.mp
        ((closed_eval (V := P) OpenTuring.SetTheory.Choice.pointedSentence).mpr ((OpenTuring.SetTheory.Choice.models_iff_pointed (V := P)).mpr dc))))
  have seqFn : s ∈ H ^ (ω : P) := len ▸ seq_function_into seq (fun x hx => by
    obtain ⟨i,edge⟩ := mem_range_iff.mp hx
    exact seq.znth_eq_of_mem edge ▸ orbit.stages i (len ▸ seq.lt_lh_of_mem edge))
  have mapFn := (OpenTuring.SetTheory.Graphs.functionGraph_defines.iff ![e s,e H,e (ω : P)]).mp
    ((acrossThree OpenTuring.SetTheory.Graphs.functionGraph s H (ω : P)).mp
      ((OpenTuring.SetTheory.Graphs.functionGraph_defines.iff ![s,H,(ω : P)]).mpr seqFn))
  rw [ωeq] at mapFn
  have shifts (i : M) (hi : i ∈ (ω : M)) : znth (e s) i ∈ e H := by
    have q : Seq (e s) := ⟨IsFunction.of_mem mapFn,ω,domain_eq_of_mem_function mapFn,inferInstance⟩
    exact (mem_of_mem_functions mapFn (q.znth ((q.lh_eq_of (domain_eq_of_mem_function mapFn)).symm ▸ hi))).2
  have bad : BadIndex (e C) (e γ) (e a) := (badIndex_defines.iff ![e C,e γ,e a]).mp
    ((acrossThree badIndexDef C γ a).mp ((badIndex_defines.iff ![C,γ,a]).mpr badA))
  obtain ⟨δ,γδ,δH,cl,ξ,badAt⟩ := reflected_stage_from_reserve_record record ordΘ stageC mh rfl hcl rank powerM natM ωCM dcM
    (fun i hi live => (full i hi).choose_spec) peak action ((eMem K H).mp orbit.below) shifts ((eMem s C).mp sC)
    ((eMem β K).mp βκ) ((eMem γ β).mp γβ) (ωeq ▸ (eMem (ω : P) β).mp ωβ) bad
  obtain ⟨u,v,t,eu,ev,et,badRule⟩ := badAt
  obtain ⟨rule,_,ruleBad⟩ := (bad_rule_in_stage (stages_transitive (℘ (cumulativeLevel δ.val)) ξ) u v t).mp badRule
  rw [eu,ev,et] at ruleBad
  have earlier := (shortBad_eval (e H) (e γ)).mpr ⟨δ,δH,γδ,cl,rule,ruleBad⟩
  obtain ⟨d,dH,γd,dc,r,wrong⟩ := (shortBad_eval H γ).mp ((acrossTwo shortBadDef H γ).mpr earlier)
  exact wrong (solves_table_of_history_choice d length dc
    (subset_trans (d.ordinal.toIsTransitive.transitive _ γd) (OpenTuring.SetTheory.Rank.ordinal_subset_level d)) (short d dH γd dc) r)

/-- Promote short rank choice at every length below the common height.
The critical point is raised by an internal finite iteration chosen
from the cofinal orbit. -/
theorem _root_.OpenTuring.Theory.I0.Iteration.Witness.history_choice_below_height [Countable V]
    {height κ W X U seed : V} (w : Witness height κ W X U seed)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    let P := ConstructiblePoint X
    let C := basePoint X
    let H : P := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
    let K : P := ⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩
    OpenTuring.SetTheory.Choice.PointedDC P →
    ∀ (s γ : P), s ∈ C → ClassOrbit H K s w.classMap → Seq s → lh s = (ω : P) →
      γ ∈ H →
      (∀ δ : Ordinal P, δ.val ∈ H → γ ∈ δ.val → OpenTuring.SetTheory.Rank.SuccClosed δ →
        OrdinalChoice.HistoryChoiceOn γ (℘ (cumulativeLevel δ.val))) →
      OrdinalChoice.HistoryChoiceOn γ C := by
  letI := class_zf X
  let P := ConstructiblePoint X
  let C := basePoint X
  dsimp only
  intro dc s γ sC orbit seq len γH short
  have trace := orbit_trace_of_class w s sC seq len orbit
  let H := w.heightOrdinal.toOrdinal
  let γo := (w.heightOrdinal.of_mem (show γ.val ∈ height from γH)).toOrdinal
  let κo := w.criticalOrdinal.toOrdinal
  have ωκ : Ordinal.ω (V := V) ≤ κo := le_of_not_gt w.critical_not_natural
  have ωH : Ordinal.ω (V := V) < H := lt_of_le_of_lt ωκ (show κo < H from w.below)
  let b := max γo (Ordinal.ω (V := V))
  have small : b < H := max_lt (show γo < H from γH) ωH
  have room : b.succ < H := closed b small
  obtain ⟨ν,μ,g,t,βν,raised,tail⟩ := raise_critical_along_orbit w closed trace room
  have same : w.heightOrdinal.toOrdinal = raised.heightOrdinal.toOrdinal := Ordinal.ext rfl
  let v : P := ⟨t,class_mem (base_in_class X) tail.1⟩
  let β : P := ⟨b.succ,OpenTuring.SetTheory.Classes.ordinal_in_class X b.succ⟩
  obtain ⟨tailSeq,tailLen,orbit'⟩ := class_orbit_of_trace raised tail
  have γβ : γ ∈ β := lt_of_le_of_lt (le_max_left γo (Ordinal.ω (V := V))) b.lt_succ
  have ωβ : (ω : P) ∈ β := by
    change (ω : P).val ∈ b.succ.val
    rw [(TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem)]
    exact (show Ordinal.ω (V := V) < b.succ from lt_of_le_of_lt (le_max_right γo (Ordinal.ω (V := V))) b.lt_succ)
  exact raised.history_choice_from_reserves (same ▸ closed) dc v γ β tail.1 orbit' tailSeq tailLen γβ ωβ βν short

end OpenTuring.Theory.I0.Iteration.InverseReflection
