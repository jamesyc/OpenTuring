module
public import OpenTuring.Theory.ZF.ORear.Internal.Hull.PredicateDeduction

/-! Retraction of schematic ZF proofs to ordinary named ZF. Interpret each extra
predicate as false. To recover an arbitrary pure instance, embed its formula
*before* applying the schematic proof, not after erasing the schematic atom. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.Internal.Hull

open OpenTuring.Calculus.ORear
open OpenTuring.ClassicalProof.Named

@[simp] theorem toFormulaP_freshVar (φ : FOFormula) :
    (toFormulaP φ).freshVar = φ.freshVar := by
  induction φ <;> simp_all only [toFormulaP, FOFormulaP.freshVar, FOFormula.freshVar]

@[simp] theorem toFormulaP_ctxFreshVar (Γ : List FOFormula) :
    FOFormulaP.ctxFreshVar (Γ.map toFormulaP) = FOFormula.freshVarList Γ := by
  induction Γ <;> simp_all only [List.map, FOFormulaP.ctxFreshVar, FOFormula.freshVarList,
    toFormulaP_freshVar]

namespace FOFormulaP

def erase : FOFormulaP → FOFormula
  | .bot | .pred .. => .bot
  | .mem x y => .mem x y
  | .eq x y => .eq x y
  | .imp φ ψ => .imp φ.erase ψ.erase
  | .all x φ => .all x φ.erase

/-- Recognize exactly the image of the pure language, independently of the
proof constructor `NDP.ofPure`. -/
def isPure : FOFormulaP → Bool
  | .bot | .eq .. | .mem .. => true
  | .pred .. => false
  | .imp φ ψ => φ.isPure && ψ.isPure
  | .all _ φ => φ.isPure

@[simp] theorem erase_toFormulaP (φ : FOFormula) : (toFormulaP φ).erase = φ := by
  induction φ <;> simp_all only [toFormulaP, erase]

@[simp] theorem isPure_toFormulaP (φ : FOFormula) : (toFormulaP φ).isPure = true := by
  induction φ <;> simp_all only [toFormulaP, isPure, Bool.and_self]

theorem toFormulaP_erase {φ : FOFormulaP} (h : φ.isPure = true) :
    toFormulaP φ.erase = φ := by
  induction φ <;> simp_all only [isPure, Bool.and_eq_true, Bool.false_eq_true, erase, toFormulaP]

@[simp] theorem erase_subst (x y : Nat) (φ : FOFormulaP) :
    (φ.subst x y).erase = φ.erase.subst x y := by
  induction φ with
  | all w φ ih => by_cases hw : w = x <;> simp [erase, subst, FOFormula.subst, hw, ih]
  | _ => simp_all only [erase, subst, FOFormula.subst]

@[simp] theorem hasBound_erase (x : Nat) (φ : FOFormulaP) :
    φ.erase.hasBound x = φ.hasBound x := by
  induction φ <;> simp_all only [erase, hasBound, FOFormula.hasBound]

theorem hasFree_erase_of_false {φ : FOFormulaP} {x : Nat} (h : φ.hasFree x = false) :
    φ.erase.hasFree x = false := by
  induction φ with
  | imp φ ψ i j =>
    simp only [hasFree, Bool.or_eq_false_iff] at h
    simp only [erase, FOFormula.hasFree, i h.1, j h.2, Bool.or_self]
  | all w φ ih =>
    cases e : natEq x w <;> simp [erase, FOFormula.hasFree, hasFree, e] at h ⊢
    exact ih h
  | _ => first | exact h | rfl

end FOFormulaP

@[simp] theorem erase_ctx (Γ : List FOFormula) :
    (Γ.map toFormulaP).map FOFormulaP.erase = Γ := by
  induction Γ <;> simp_all only [List.map, FOFormulaP.erase_toFormulaP]

theorem ZFAxP.erase {φ : FOFormulaP} (h : ZFAxP φ) : ZFAx φ.erase := by
  cases h with
  | ext => rw [FOFormulaP.erase_toFormulaP]; exact .ext
  | rep ψ => exact .rep ψ.erase
  | pow => rw [FOFormulaP.erase_toFormulaP]; exact .pow
  | uni => rw [FOFormulaP.erase_toFormulaP]; exact .uni
  | inf => rw [FOFormulaP.erase_toFormulaP]; exact .inf

/-- The conclusion and every assumption are interpreted simultaneously.
No extraction of proof data from a proposition is required. -/
theorem NDP.erase {Γ : List FOFormulaP} {φ : FOFormulaP} (d : NDP ZFAxP Γ φ) :
    ND ZFAx (Γ.map FOFormulaP.erase) φ.erase := by
  induction d with
  | ax h => exact .ax h.erase
  | hyp h => exact .hyp (List.mem_map_of_mem h)
  | weaken ψ _ ih => exact ND.weaken1 ih
  | impI _ ih => exact .impI ih
  | impE _ _ i j => exact .impE i j
  | efq _ _ ih => exact .impE .efq ih
  | dne _ ih => exact .impE .dne ih
  | allI h _ ih =>
    refine ND.allI_free ?_ ih
    intro ψ hψ
    obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hψ
    exact FOFormulaP.hasFree_erase_of_false (FOFormulaP.freshCtx_forall h χ hχ)
  | allE hx hy _ ih =>
    rw [FOFormulaP.erase_subst]
    exact .allE (by rw [FOFormulaP.hasBound_erase]; exact hx)
      (by rw [FOFormulaP.hasBound_erase]; exact hy) ih
  | allDist _ ih => exact .impE .allDist ih
  | eqRefl x => exact .eqRefl x
  | eqTrans x y z => exact .eqTrans x y z
  | eqMemL x y z => exact .eqMemL x y z
  | eqMemR x y z => exact .eqMemR x y z
  | eqPred _ _ _ _ _ => exact .impI (.impI ND.hyp0)
  | ofPure _ h => rw [erase_ctx, FOFormulaP.erase_toFormulaP]; exact h

theorem NDP.retract {Γ : List FOFormula} {φ : FOFormula}
    (d : NDP ZFAxP (Γ.map toFormulaP) (toFormulaP φ)) : ND ZFAx Γ φ := by
  simpa only [erase_ctx, FOFormulaP.erase_toFormulaP] using d.erase

end OpenTuring.Theory.ZF.ORear.Internal.Hull
