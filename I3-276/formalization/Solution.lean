module
public import I3_276.Compatibility.Arithmetic
public import I3_276.Compatibility.Machine
public import I3_276.Calibration.LexicalPlacement
public import I3_276.Calibration.ModelBackend
public import I3_276.Search.ModelExact
public import I3_276.Proof.Standard

open OpenTuring.Logic.Membership
@[expose] public section

namespace I3_276

/-- In every model of PA, an internally coded collapse gives a finite
halting history for the 276-state transition table in that same model. -/
theorem codedCollapseAccepted : CodedCollapseAccepted :=
  codedCollapseAccepted_of_sourceProgram (fun _ _ _ => ModelSearch.main_total)
    (fun _ _ _ => ModelSearch.main_exact) Lexical.lexical_placed
    (modelBackend_of_decoder VM.Decoder.checked)

/-- Under consistency of ZFC + I3, the theory cannot establish that the
machine runs forever. -/
theorem nonhalting_unprovable (h : Shared.Theory.Consistent) :
    ¬ Shared.Theory.Provable (Neg haltingSentence) :=
  nonhalting_unprovable_of_coded_completeness codedCollapseAccepted h

/-- Exact equivalence for the frozen statement's machine and theory. -/
theorem nonhalting_iff_consistency :
    (¬ PalomarI3380.HaltsFrom machine PalomarI3380.blank) ↔ Theory.Consistent :=
  (not_congr Compatibility.halts_iff).trans
    (shared_nonhalting_iff_consistency.trans Compatibility.consistent_iff.symm)

/-- Conditional independence for the literal machine on a blank tape. -/
theorem exactClaim : IndependenceChallenge := by
  let H := Compatibility.toStatement.formula haltingSentence
  have proved : Theory.Provable H ↔ Shared.Theory.Provable haltingSentence := by
    simpa only [H, Compatibility.formula_toShared_toStatement] using Compatibility.provable_iff H
  have negation : Compatibility.toShared.formula (PalomarI3380.Logic.Neg H) = Neg haltingSentence := by
    change Neg (Compatibility.toShared.formula (Compatibility.toStatement.formula haltingSentence)) = _
    rw [Compatibility.formula_toShared_toStatement]
  have refuted : Theory.Provable (PalomarI3380.Logic.Neg H) ↔ Shared.Theory.Provable (Neg haltingSentence) :=
    negation ▸ Compatibility.provable_iff (PalomarI3380.Logic.Neg H)
  refine ⟨H, ⟨(Compatibility.toStatement.bound haltingSentence 0).mpr haltingSentence_represents.1, ?_⟩, ?_, ?_⟩
  · intro V E nonempty model env
    exact (Compatibility.toStatement.eval E haltingSentence env).trans
      ((haltingSentence_represents.2 V E nonempty ((Compatibility.model_iff E).mp model) env).trans
        (Compatibility.internalHalts_iff E).symm)
  · intro h
    exact ⟨nonhalting_iff_consistency.mpr h,
      fun hp => nonhalting_unprovable (Compatibility.consistent_iff.mp h) (refuted.mp hp)⟩
  · intro h
    have sound := Compatibility.toStatement.arithmeticSound h
    exact ⟨fun hp => halting_unprovable sound (proved.mp hp),
      fun hp => nonhalting_unprovable
        (OpenTuring.Logic.FirstOrder.sigmaReading.consistent_of_soundness
          OpenTuring.Theory.I3.ZFCI3Axiom sound) (refuted.mp hp)⟩

end I3_276
