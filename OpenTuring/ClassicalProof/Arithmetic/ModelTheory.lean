/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Translation
public import OpenTuring.Arithmetic.Model.Theory

/-! Transfer elementary laws and a selected induction family from named syntax.
Full PA, algebraic structures, and sequence coding are not imported. -/

@[expose] public section

namespace OpenTuring.ClassicalProof.Arithmetic.Translation

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model

variable {M : Type u} [PAStructure M]

/-- Both syntax backends use the same operation-law record. -/
theorem basicLaws_pam [ArithmeticLaws M] : BasicLaws (PAM M) := by
  change ArithmeticLaws (PAM M)
  infer_instance

/-- Only translated formulas in the requested family need named induction. -/
theorem inductionFamily_of_named {admitted : PAFormula → Prop}
    [FormulaInduction M admitted] (family : InductionFamily)
    (included : ∀ n (φ : L_arith.BoundedFormula Empty (n + 1)),
      family n φ → admitted (bfToPA φ)) : family.Holds (PAM M) := by
  intro n φ allowed ps h0 hs x
  let v : Nat → PAM M := fun k => if hk : k < n then ps ⟨k, hk⟩ else 0
  have hupd : ∀ a : PAM M, ∀ i : Fin (n + 1),
      Function.update v n a i.val = Fin.snoc (α := fun _ => PAM M) ps a i := by
    intro a i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.val_castSucc, Fin.snoc_castSucc,
        Function.update_of_ne (Nat.ne_of_lt j.isLt), v, j.isLt, ↓reduceDIte]
  have hv0 : PAFormula.HoldsIn (Function.update v n PAStructure.zero) (bfToPA φ) :=
    (holdsIn_bfToPA φ (Function.update v n 0) (Fin.snoc ps 0) (hupd 0)).mpr h0
  have hvs : ∀ a : PAM M,
      PAFormula.HoldsIn (Function.update v n a) (bfToPA φ) →
      PAFormula.HoldsIn (Function.update v n (PAStructure.succ a)) (bfToPA φ) := fun a ha =>
    (holdsIn_bfToPA φ (Function.update v n (PAM.succ a)) (Fin.snoc ps (PAM.succ a))
      (hupd (PAM.succ a))).mpr
        (hs a ((holdsIn_bfToPA φ (Function.update v n a) (Fin.snoc ps a) (hupd a)).mp ha))
  exact (holdsIn_bfToPA φ (Function.update v n x) (Fin.snoc ps x) (hupd x)).mp
    (FormulaInduction.ind (admitted := admitted) n (bfToPA φ) (included n φ allowed)
      v hv0 hvs x)

/-- Assemble any selected induction theory from the named capabilities. -/
theorem models_withInduction_pam [ArithmeticLaws M] {admitted : PAFormula → Prop}
    [FormulaInduction M admitted] (family : InductionFamily)
    (included : ∀ n (φ : L_arith.BoundedFormula Empty (n + 1)),
      family n φ → admitted (bfToPA φ)) : PAM M ⊨ withInduction family :=
  model_of_capabilities basicLaws_pam (inductionFamily_of_named family included)

end OpenTuring.ClassicalProof.Arithmetic.Translation
