module

public import OpenTuring.Calculus.BinaryImplication.Model

/-! Separation and injectivity of binary formula tags in arbitrary PA models. -/

@[expose] public section
namespace OpenTuring.Calculus.BinaryImplication.Model

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

private theorem two_mul (x : A) : mulA A (ofNatA A 2) x = addA A x x := by
  change mulA A (succA A (succA A (zeroA A))) x = _
  rw [pa_succ_mul hPA, pa_succ_mul hPA, pa_zero_mul hPA, pa_zero_add hPA]

private theorem two_ne_zero : ofNatA A 2 ≠ zeroA A :=
  (basicLaws_of_model hPA).succ_ne_zero _

theorem atom_div (a b : A) :
    divA A (atom a b) (ofNatA A 2) = pairC A b a := by
  change divA A (addA A (pairC A b a) (pairC A b a)) (ofNatA A 2) = _
  rw [← two_mul hPA, pa_div_mul_cancel_left hPA (two_ne_zero hPA)]

theorem atom_mod (a b : A) : modA A (atom a b) (ofNatA A 2) = zeroA A := by
  apply (pa_div_eq_of_eq_mul_add hPA (two_ne_zero hPA) (q := pairC A b a) ?_
    ((pa_ofNat_lt_iff hPA).mpr (by decide : 0 < 2))).2
  rw [two_mul hPA, pa_ofNat_zero, (basicLaws_of_model hPA).add_zero]
  rfl

theorem imp_mod (a b : A) : modA A (imp a b) (ofNatA A 2) = ofNatA A 1 := by
  apply (pa_div_eq_of_eq_mul_add hPA (two_ne_zero hPA) (q := pairC A b a) ?_
    ((pa_ofNat_lt_iff hPA).mpr (by decide : 1 < 2))).2
  rw [two_mul hPA]
  change succA A (addA A (pairC A b a) (pairC A b a)) =
    addA A (addA A (pairC A b a) (pairC A b a)) (succA A (zeroA A))
  rw [(basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]

theorem atom_ne_imp (a b c d : A) : atom a b ≠ imp c d := by
  intro equality
  have tags := congrArg (fun value => modA A value (ofNatA A 2)) equality
  rw [atom_mod hPA, imp_mod hPA] at tags
  exact (basicLaws_of_model hPA).succ_ne_zero _ tags.symm

theorem atom_eq {a b c d : A} : atom a b = atom c d ↔ a = c ∧ b = d := by
  constructor
  · intro equality
    have pairs := congrArg (fun value => divA A value (ofNatA A 2)) equality
    rw [atom_div hPA, atom_div hPA] at pairs
    have left := congrArg (sndC A) pairs
    have right := congrArg (fstC A) pairs
    simpa only [pa_fstC_pairC hPA, pa_sndC_pairC hPA] using And.intro left right
  · rintro ⟨rfl, rfl⟩
    rfl

theorem imp_eq {a b c d : A} : imp a b = imp c d ↔ a = c ∧ b = d := by
  constructor
  · intro equality
    exact (atom_eq hPA).mp ((basicLaws_of_model hPA).succ_inj equality)
  · rintro ⟨rfl, rfl⟩
    rfl

end OpenTuring.Calculus.BinaryImplication.Model
