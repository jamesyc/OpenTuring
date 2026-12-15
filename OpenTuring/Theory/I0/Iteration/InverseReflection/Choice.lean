module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.PeakReserve
public import OpenTuring.Theory.I0.Iteration.Limit.DiagonalLowerGraph
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Condition
public import OpenTuring.Theory.I0.Iteration.InverseReflection.OrbitShift
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Theta
public import OpenTuring.Theory.I0.Iteration.Limit.LimitOrbitTransfer

public section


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
  let := class_zf X
  let P := ConstructiblePoint X
  let C := basePoint X
  let H : P := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
  let K : P := ⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩
  dsimp only
  intro dc s γ β sC orbit seq len γβ ωβ βκ short
  let R := cumulativeLevel H
  let h := orbit.heightOrdinal.toOrdinal
  have power : C = ℘ R := w.source_orbit_levels.2.symm.trans (OpenTuring.SetTheory.Rank.level_succ h)
  have hclosed := source_height_closed orbit.heightOrdinal w.heightOrdinal closed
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
  have badA : BadIndex C γ a := by
    let d := aOrd.toOrdinal
    have before := stages_subset C (show d ≤ d.succ from d.lt_succ.le)
    obtain ⟨_,wIn,cIn,gIn,r,hr,failure⟩ := first.1
    exact ⟨d.succ.ordinal,before _ wIn,before _ cIn,before _ gIn,r,before _ hr,failure⟩
  obtain ⟨M,str,inh,e,zf,levels,p,g,countable,elementary,_,reserve⟩ :=
    peak_reserve_extension w closed dc s β θ a₀ sC orbit seq len ωβ βκ least θLimit aθ aOrd aFixed
  let : Countable M := countable (inferInstance : Countable P)
  have bad : BadIndex (e C) (e γ) (e a) := (badIndex_defines.iff (e ∘ ![C,γ,a])).mp
    ((firstOrder_across e elementary badIndexDef ![C,γ,a]).mp ((badIndex_defines.iff ![C,γ,a]).mpr badA))
  have parameter : e γ ∈ e β := (elementary (.mem 0 1 : Formula 2) ![γ,β]).mp γβ
  obtain ⟨δ,γδ,δH,cl,ξ,badAt⟩ :=
    reflected_stage_from_reserve_record reserve.record reserve.theta reserve.transitive
      reserve.height.toOrdinal rfl reserve.closed reserve.rank reserve.power reserve.naturals
      reserve.omega reserve.dc reserve.full reserve.peak reserve.action reserve.below reserve.shifts
      reserve.sequence reserve.bound parameter reserve.infinite bad
  obtain ⟨u,v,t,eu,ev,et,badRule⟩ := badAt
  obtain ⟨rule,_,ruleBad⟩ := (bad_rule_in_stage (stages_transitive (℘ (cumulativeLevel δ.val)) ξ) u v t).mp badRule
  rw [eu,ev,et] at ruleBad
  have earlier := (shortBad_eval (e H) (e γ)).mpr ⟨δ,δH,γδ,cl,rule,ruleBad⟩
  have names : e ∘ (![H,γ] : Fin 2 → P) = ![e H,e γ] := by funext i; fin_cases i <;> rfl
  obtain ⟨d,dH,γd,dc,r,wrong⟩ := (shortBad_eval H γ).mp
    ((firstOrder_across e elementary shortBadDef ![H,γ]).mpr (names.symm ▸ earlier))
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
  let := class_zf X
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
