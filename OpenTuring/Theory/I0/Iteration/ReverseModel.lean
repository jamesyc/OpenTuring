module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingOuterOmega
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingOuterSmall
public import OpenTuring.Theory.I0.Iteration.Limit.LimitOrbitTransfer
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.ActualMaster
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.FirstStageCases
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.FullPowerChart
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.MasterTarget

public section


open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.FirstOrder
open scoped OpenTuring.FirstOrder.DirectTranslation
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open RankGround OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RelativeHierarchy OpenTuring.Theory.I0.Iteration InverseReflection OpenTuring.SetTheory.OrdinalChoice Iteration
attribute [local instance] OpenTuring.Theory.I0.Iteration.stageSetStructure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]

/-- When a length of choice fails, use the full inverse-limit generic
through the master condition. The bounded stages give choice and the
rank-name chart needed by the two-model lift. -/
private theorem forcing_case {height κ W X U graph s k : V} (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (trace : OrbitTrace height X U κ s) (d : DiagonalGround X k) :
    letI := class_zf X
    letI := class_zf (extensionBase X k)
    let A := ConstructiblePoint X
    let H : A := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
    let h := ((TransitiveClass.ordinal_iff H).mpr w.heightOrdinal).toOrdinal
    ∀ [Nonempty (Points h)] [(Points h)↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
      (∀ x ∈ ℘ (basePoint X), At (fun a b : V => a ∈ b) k x.val (w.classMap x).val) →
      (∃ θ : Ordinal (Points h), ¬HistoryChoice θ.val) →
        ∃ (M : Type) (_ : Nonempty M) (structureM : SetStructure M), letI := structureM
          M↓[ℒₛₑₜ] ⊧* OpenTuring.Theory.I0.zfcI0 ∧ ∀ φ : ArithmeticSentence,
            (ExtendedPoint X k)↓[ℒₛₑₜ] ⊧ OpenTuring.OmegaInterpretation.arithmeticTranslation.translate φ ↔
            M↓[ℒₛₑₜ] ⊧ OpenTuring.OmegaInterpretation.arithmeticTranslation.translate φ := by
  letI := class_zf X
  letI := class_zf (extensionBase X k)
  let A := ConstructiblePoint X
  let C := basePoint X
  let H : A := ⟨height,OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
  let h := ((TransitiveClass.ordinal_iff H).mpr w.heightOrdinal).toOrdinal
  let j := w.classMap
  have elem : Elementary (· ∈ ·) j := w.classMap_elementary
  dsimp only
  intro _ _ reads failure
  obtain ⟨seq,_,orbit⟩ := class_orbit_of_trace w trace
  obtain ⟨ωh,clock,past,groundDC⟩ := class_orbit_ground_clock w closed dc trace
  have hclosed : OpenTuring.SetTheory.Rank.SuccClosed h := by
    intro a ah
    let b : Ordinal V := ⟨a.val.val,(TransitiveClass.ordinal_iff a.val).mp a.ordinal⟩
    have small : a.val.val ∈ height := Ordinal.lt_def.mp ah
    change (succ a.val).val ∈ height
    rw [TransitiveClass.succ_val]
    exact Ordinal.lt_def.mp (closed b (Ordinal.lt_def.mpr small))
  obtain ⟨seed,nat,strict,seedReg,_,seedShort,_,schedule,fn,atW,_,table,graphEq,rows,fixP,fixR,master⟩ :=
    w.actual_master_of_rank_failure closed dc trace failure
  obtain ⟨sup,valid,cuts⟩ := outer_cutoff_validity h elem orbit seq hclosed seed nat seedReg seedShort fn atW
  have big (i : A) (hi : i ∈ h.val) := (valid i hi).1
  have later (i : A) (hi : i ∈ h.val) := (valid i hi).2.2.2.2
  obtain ⟨labels,next⟩ := outer_capture_labels h (OpenTuring.SetTheory.Rank.ordinal_subset_level h _ ωh) seed.val nat fn atW big later
  have nonzero : (∅ : A) ∉ finalCuts schedule := fun hz => not_mem_empty (cuts ∅ hz).2.1.2.1
  have ord (i : A) (hi : i ∈ h.val) := (rows i hi).1
  have pos (i : A) (hi : i ∈ h.val) := (rows i hi).2.1
  have reg (i : A) (hi : i ∈ h.val) := (rows i hi).2.2.1
  have short (i : A) (hi : i ∈ h.val) := (rows i hi).2.2.2
  have strictWidths := outer_widths_above_omega h seed strict fn atW big later
  have ωclosed := table.full_omega_closed groundDC ord pos strictWidths reg (fun c hc => (cuts c hc).2.1)
  let full := table.order_laws nonzero pos h le_rfl
  have rank : C = cumulativeLevel h.succ.val := w.source_orbit_levels.2.symm
  have ps : limitPoset (posets table.graph) (finalCuts schedule) h.val ⊆ C := by
    rw [graphEq,rank]
    exact outer_full_poset_subset h hclosed fn
  have topFix := (topThread_elementary elem h.val).trans (congrArg topThread orbit.fixedHeight)
  let c : A := ⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩
  have move : ∃ x ∈ h.val, j x ≠ x :=
    ⟨c,orbit.below,fun eq => mem_irrefl c ((congrArg (fun x : A => c ∈ x) eq).mp orbit.rises)⟩
  apply d.target_from_master j elem h reads hclosed ωh rank orbit.fixedHeight w.classMap_fixes_naturals move
    ps fixP fixR topFix full master
  intro G
  letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
  have long := outer_inverse_limit_choice h elem orbit hclosed fn table ord pos sup
    (fun i hi => ⟨big i hi,(valid i hi).2.1⟩) later cuts reg short full G
  have bounded := table.full_rank_has_bounded_names nonzero hclosed ord pos (fun i hi => (labels i hi).2)
    reg short (fun i hi => ⟨big i hi,(valid i hi).2.1,(valid i hi).2.2.1,(labels i hi).1,(valid i hi).2.2.2.1⟩)
    later cuts next full G
  obtain ⟨T,sub,E,ef,onto⟩ := table.successor_rank_chart full G hclosed ωh clock past groundDC ωclosed long bounded
  exact ⟨long,T,fun a ha => (congrArg (fun b : A => a ∈ b) rank).mpr (sub a ha),E,ef,onto⟩

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- The reverse construction preserves every arithmetic sentence, including
sentences evaluated on nonstandard naturals in the source model. -/
theorem models_i0_preserving_arithmetic (model : V↓[ℒₛₑₜ] ⊧* OpenTuring.SetTheory.Rank.rankChoiceTheory) :
    ∃ (M : Type) (_ : Nonempty M) (s : SetStructure M),
      letI := s
      M↓[ℒₛₑₜ] ⊧* OpenTuring.Theory.I0.zfcI0 ∧ ∀ φ : ArithmeticSentence,
        V↓[ℒₛₑₜ] ⊧ OpenTuring.OmegaInterpretation.arithmeticTranslation.translate φ ↔
        M↓[ℒₛₑₜ] ⊧ OpenTuring.OmegaInterpretation.arithmeticTranslation.translate φ := by
  letI : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := ⟨fun σ ax => model.models_set (Or.inl ax)⟩
  obtain ⟨N,ne,nstr,zf,ncount,height,κ,W,X,U,graph,s,w,closed,trace,dc,k,d,reads,arith⟩ :=
    source_for_first_stage (V := V) model
  letI := nstr
  letI := ne
  letI := zf
  letI := ncount
  letI := class_zf X
  letI := class_zf (extensionBase X k)
  obtain ⟨rankInhabited,rankZF,alternatives⟩ := w.first_stage_cases closed trace d
  letI := rankInhabited
  letI := rankZF
  have result := alternatives.elim (forcing_case w closed dc trace d reads) id
  obtain ⟨M,inh,structM,target,pres⟩ := result
  exact ⟨M,inh,structM,target,fun φ => (arith φ).trans (pres φ)⟩

end OpenTuring.SetTheory.Forcing
