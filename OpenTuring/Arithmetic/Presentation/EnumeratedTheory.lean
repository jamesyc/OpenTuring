module
public import OpenTuring.Arithmetic.Presentation.CraigPadding
public import Foundation.FirstOrder.Arithmetic.Prenex

/-! A Σ₁ enumeration of sentence codes presents a Δ₁ theory in any effective language.
The witness for membership is encoded as a conjunction with a string of truths. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Craig

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable (enumerates : 𝚺ᴬ₁.Semisentence 1)

noncomputable def enumerationMatrix : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (Arithmetic.exists_matrix_provable 𝗜𝚺₁ enumerates.sigma_prop).choose.val

/-- Foundation supplies a bounded check for the witness of a Σ₁ enumeration. -/
noncomputable def CertificateCheck.ofEnumeration : CertificateCheck where
  formula := .mkDelta (.mkSigma “code stamp. !(enumerationMatrix enumerates) stamp code”)
                      (.mkPi “code stamp. !(enumerationMatrix enumerates) stamp code”)
  proper _ _ _ := by intro e; rfl

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem certified_iff (code : V) : enumerates.val.Evalb ![code] ↔
    ∃ stamp : V, (CertificateCheck.ofEnumeration enumerates).formula.val.Evalb ![code,stamp] := by
  have h := (models_iff_of_provable_iff
    (Arithmetic.exists_matrix_provable 𝗜𝚺₁ enumerates.sigma_prop).choose_spec V ![code]).trans
    Semiformula.eval_ex
  simpa [CertificateCheck.ofEnumeration, enumerationMatrix, Matrix.comp_vecCons'] using h

variable (L : FFL.FirstOrder.Language) [L.Encodable] [L.LORDefinable]

noncomputable abbrev enumeratedTheory := Language.paddedTheory L (CertificateCheck.ofEnumeration enumerates)

private theorem shift_verums (stamp : V) : shift L (qqVerums stamp) = qqVerums stamp := by
  induction stamp using ISigma1.sigma1_succ_induction
  · definability
  · simp
  · rename_i n ih
    rw [qqVerums_succ, shift_and (by simp) (IsSemiformula.qqVerums (n := 0) n).isUFormula,
      shift_verum, ih]

theorem exists_padding {p : V} (well : IsFormula L p) (closed : shift L p = p)
    (admitted : enumerates.val.Evalb ![p]) :
    ∃ stamp : V, (p ^⋏ qqVerums stamp) ∈ (enumeratedTheory enumerates L).Δ₁Class := by
  obtain ⟨stamp,accepted⟩ := (certified_iff enumerates p).mp admitted
  refine ⟨stamp, (Language.paddedAxiom_iff L _ _).mpr ?_⟩
  refine ⟨p, (lt_K!_left _ _).le, stamp, (le_qqVerums _).trans (lt_K!_right _ _).le,
    rfl, well, closed, ?_, accepted⟩
  simp [well.isUFormula, (IsSemiformula.qqVerums (n := (0 : V)) stamp).isUFormula,
    closed, shift_verums L]

end OpenTuring.Arithmetic.Craig
