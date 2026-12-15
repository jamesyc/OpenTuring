module
public import OpenTuring.Arithmetic.Interpretation.AxStep
public import OpenTuring.Arithmetic.Presentation.PaddingProof

/-! Translate Craig-padded axioms after decoding their evidence. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Interpretation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Arithmetic.Padding

variable {Target : Language} [Target.Encodable] [Target.LORDefinable]
variable (ι : Interp Target) {U : Theory Target} [U.Δ₁]
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [OpenTuring.FirstOrder.RelationalLanguage Target M]

/-- A derivation of the marker-closed translation suffices. The padding
length is an arbitrary element of the same model, not an external index. -/
theorem padded_step {s marker : M} (w : M) (valid : IsFormula ℒₒᵣ s)
    (term : IsSemiterm Target 0 marker) (left : Derivable U (insert (kax ι s) (0 : M))) :
    Derivable U (insert (neg Target (markAt ι marker)) (insert (J ι marker 0 (s ^⋏ qqVerums w)) (0 : M))) := by
  have negMark := IsSemiformula.neg_iff.mpr (markAt_semiformula ι term)
  have body := J_semiformula ι 0 s valid marker term
  have translated : Derivable U (insert (neg Target (markAt ι marker))
      (insert (J ι marker 0 s) (0 : M))) := by
    apply derivable_of_kax' ι valid term
    refine Derivable.wk (insert_formulaSet (kax_formula ι valid) (pair_formulaSet negMark body)) ?_ left
    intro x hx
    simp only [mem_bitInsert_iff, not_mem_zero, or_false] at hx
    exact mem_bitInsert_iff.mpr (Or.inl hx)
  rw [J_and valid.isUFormula (IsSemiformula.qqVerums (n := 0) w).isUFormula, J_verums]
  have pad : IsFormula Target (qqVerums w : M) := IsSemiformula.qqVerums w
  have assembled : IsFormula Target (J ι marker 0 s ^⋏ qqVerums w) := by simp [body, pad]
  have frame := pair_formulaSet negMark assembled
  refine Derivable.and_m (p := J ι marker 0 s) (q := qqVerums w) (by simp)
    ?_ (derivable_verums frame w)
  exact Derivable.wk (insert_formulaSet body frame) (insert_sub (by simp) (by simp)) translated

/-- When evidence is itself a padded target axiom, project its left
conjunct before applying the same interpretation step. -/
theorem padded_step_of_axiom {s marker w : M} (valid : IsFormula ℒₒᵣ s)
    (term : IsSemiterm Target 0 marker) (ax : kax ι s ^⋏ qqVerums w ∈ U.Δ₁Class) :
    Derivable U (insert (neg Target (markAt ι marker)) (insert (J ι marker 0 (s ^⋏ qqVerums w)) (0 : M))) :=
  padded_step ι w valid term (derivable_of_padded (kax_formula ι valid)
    (IsSemiformula.qqVerums w) (fun x hx => by simp at hx) ax)

end OpenTuring.Arithmetic.Interpretation
