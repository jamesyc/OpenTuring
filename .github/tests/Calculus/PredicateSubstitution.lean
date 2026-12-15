module
import OpenTuring.ClassicalProof.Arithmetic.Internal.PredicateSubstitution

open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.Arithmetic.Model

variable {M : Type} [PAStructure M] [PAModel M]

-- No assumption that M is the standard model of arithmetic.
example (p d h t j x : PAM M) (hne : j ≠ p) :
    instPredA p d h t (fAllA x (fPredA j 0)) = fAllA x (fPredA j 0) := by
  rw [instPredA_all, instPredA_pred, ite_eq_right hne]

example (p d h t a b : PAM M) :
    instPredA p d h t (fPredA p (fConsA a (fConsA b 0))) = subst2A d h a b t := by
  rw [instPredA_pred, ite_eq_left rfl, fListGetA_cons_zero, fListGetA_cons_one, fListGetA_cons_zero]

example (p a : PAM M) : predLenBadA p (fPredA p (fConsA a 0)) = 1 := by
  rw [predLenBadA_pred, ite_eq_left rfl, fListTailA_cons, ite_eq_left (Or.inr rfl)]

example (p : PAM M) : predLenBadA p (fPredA p 0) = 1 := by
  rw [predLenBadA_pred, ite_eq_left rfl, ite_eq_left (Or.inl rfl)]

example (p a b : PAM M) : predLenBadA p (fPredA p (fConsA a (fConsA b 0))) = 0 := by
  rw [predLenBadA_pred, ite_eq_left rfl, fListTailA_cons]
  exact ite_eq_right (fun h ↦ h.elim (fConsA_ne_zero _ _) (fConsA_ne_zero _ _))
