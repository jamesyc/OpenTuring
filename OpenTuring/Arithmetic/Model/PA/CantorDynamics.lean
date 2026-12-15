module

public import OpenTuring.Arithmetic.Model.PA.Pairing

/-! Diagonal Cantor recurrences valid for all elements of a PA model. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model
open _root_.FirstOrder _root_.FirstOrder.Language

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_pairC_zero : pairC A (zeroA A) (zeroA A) = zeroA A := by
  simp only [pairC, cPairA, (basicLaws_of_model hPA).add_zero, pa_tri_zero hPA]

theorem pa_pairC_axis (x : A) : pairC A x (zeroA A) = triA A x := by
  simp only [pairC, cPairA, pa_zero_add hPA, (basicLaws_of_model hPA).add_zero]

theorem pa_pairC_factor (x y : A) :
    addA A y (pairC A (addA A x y) (zeroA A)) = pairC A x y := by
  rw [pa_pairC_axis hPA]
  unfold pairC cPairA
  rw [pa_add_comm hPA y x, pa_add_comm hPA y]

theorem pa_pairC_axis_succ (x : A) :
    pairC A (succA A x) (zeroA A) =
      addA A (pairC A x (zeroA A)) (succA A x) := by
  rw [pa_pairC_axis hPA, pa_pairC_axis hPA, pa_tri_succ hPA]

/-- Passing the end of a diagonal increments the encoded number. -/
theorem pa_pairC_wrap (y : A) :
    pairC A (succA A y) (zeroA A) = succA A (pairC A (zeroA A) y) := by
  simp only [pairC, cPairA, pa_zero_add hPA, (basicLaws_of_model hPA).add_zero,
    pa_tri_succ hPA, (basicLaws_of_model hPA).add_succ]

/-- Moving along a diagonal increments the encoded number. -/
theorem pa_pairC_next (x y : A) :
    pairC A x (succA A y) = succA A (pairC A (succA A x) y) := by
  unfold pairC cPairA
  rw [pa_succ_add hPA, (basicLaws_of_model hPA).add_succ,
    (basicLaws_of_model hPA).add_succ]

theorem pa_fstC_zero : fstC A (zeroA A) = zeroA A := by
  simpa only [pa_pairC_zero hPA] using pa_fstC_pairC hPA (zeroA A) (zeroA A)

theorem pa_sndC_zero : sndC A (zeroA A) = zeroA A := by
  simpa only [pa_pairC_zero hPA] using pa_sndC_pairC hPA (zeroA A) (zeroA A)

end OpenTuring.Arithmetic.Model
