module
public import OpenTuring.Arithmetic.Interpretation.Companion
public import OpenTuring.Arithmetic.Presentation.PaddingProof
public import OpenTuring.Arithmetic.Interpretation.Marker
@[expose] public section


namespace OpenTuring.Arithmetic.Interpretation.Companion
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Arithmetic.Padding

variable {Target : Language} [Target.Encodable] [Target.LORDefinable]
variable (ι : Interp Target) {U : Theory Target} [U.Δ₁]
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem axiomStep [OpenTuring.FirstOrder.RelationalLanguage Target M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : AxStep ι (theory ι U) U M := by
  intro p member marker term
  obtain ⟨s,_,w,_,rfl,valid,_,_,certificate⟩ :=
    (OpenTuring.Arithmetic.Craig.Language.paddedAxiom_iff ℒₒᵣ (certificates ι U) p).mp member
  have checked : Proof U w (kax ι s) :=
    (certificate_defined ι U (M := M)).df ![s,w] |>.mp certificate
  have left : Derivable U (insert (kax ι s) (0 : M)) :=
    Provable.toDerivable ⟨w,checked⟩
  let negative := neg Target (markAt ι marker)
  let translated := J ι marker 0 s
  have markFormula : IsFormula Target (markAt ι marker) :=
    markAt_semiformula ι term
  have notMark : IsFormula Target negative := IsSemiformula.neg_iff.mpr markFormula
  have bodyFormula : IsFormula Target translated := J_semiformula ι 0 s valid marker term
  have frame := pair_formulaSet notMark bodyFormula
  have inContext :
      Derivable U (insert (kax ι s) (insert negative (insert translated (0 : M)))) := by
    refine Derivable.wk (insert_formulaSet (kax_formula ι valid) frame) ?_ left
    intro a ha
    simp only [mem_bitInsert_iff, not_mem_zero, or_false] at ha
    exact mem_bitInsert_iff.mpr (Or.inl ha)
  have premise : Derivable U (insert negative (insert translated (0 : M))) :=
    derivable_of_kax' ι valid term inContext
  have pad : IsFormula Target (qqVerums w : M) := IsSemiformula.qqVerums w
  rw [J_and valid.isUFormula (IsSemiformula.qqVerums (n := 0) w).isUFormula, J_verums]
  change Derivable U (insert negative (insert (translated ^⋏ qqVerums w) (0 : M)))
  have paddingContext : IsFormulaSet Target (insert negative (insert (translated ^⋏ qqVerums w) (0 : M))) :=
    pair_formulaSet notMark (by simp [bodyFormula,pad])
  have bodyMember : translated ^⋏ qqVerums w ∈ (insert negative (insert (translated ^⋏ qqVerums w) (0 : M))) :=
    mem_bitInsert_iff.mpr (Or.inr (mem_bitInsert_iff.mpr (Or.inl rfl)))
  refine Derivable.and_m (p := translated) (q := qqVerums w) bodyMember
    ?_ (derivable_verums (U := U) paddingContext w)
  refine Derivable.wk (insert_formulaSet bodyFormula paddingContext) ?_ premise
  intro a ha
  simp only [mem_bitInsert_iff,not_mem_zero,or_false] at ha
  rcases ha with rfl | rfl
  · exact mem_bitInsert_iff.mpr (Or.inr (mem_bitInsert_iff.mpr (Or.inl rfl)))
  · exact mem_bitInsert_iff.mpr (Or.inl rfl)


/-- A proof that the marker is inhabited closes the refutation even when that sentence
is a theorem of the target rather than one of its stated axioms. -/
theorem refutation [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [OpenTuring.FirstOrder.RelationalLanguage Target M]
    (facts : InterpFacts ι U)
    (inhabited : Derivable U (insert (^∃ (markAt ι (^#0 : M))) (0 : M)))
    (proof : Bootstrapping.Provable (theory ι U) (^⊥ : M)) : Bootstrapping.Provable U (^⊥ : M) := by
  obtain ⟨x,hx⟩ := stage_one (theory ι U) facts (axiomStep ι) proof
  exact refute_of_marker_proof ι inhabited hx

end OpenTuring.Arithmetic.Interpretation.Companion
