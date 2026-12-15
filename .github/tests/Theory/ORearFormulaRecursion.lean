module
import OpenTuring.ClassicalProof.Arithmetic.Internal.FormulaDepth
import OpenTuring.ClassicalProof.Arithmetic.Internal.SyntaxTransform
import OpenTuring.Theory.ZF.ORear.Internal.DecodeCGB2
import OpenTuring.Theory.ZF.ORear.Internal.FreeSubstitution
import OpenTuring.Theory.ZF.ORear.Internal.QuantifierRules

/-! Check the grouped step API and the distinct interpretations of the same syntax.
An arbitrary lookup can return 0 for a vacuous body. In that case the two binder
rules must disagree, even though successful evaluations can mask this difference. -/
set_option warningAsError true
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM OpenTuring.Theory.ZF.ORear.Internal

variable {M : Type} [PAStructure M] [PAModel M]

example : (FormulaDepth.spec M).Step = FormulaDepth.step := rfl
example : (relativizeWFSpec M).Step = relativizeWFStep := rfl
example : (relKSpec M).Step = relKStep := rfl
example : (noPredSpec M).Step = noPredStep := rfl
example : (freeForSpec M).Step = freeForStep := rfl
example : (noCapSpec M).Step = noCapStep := rfl

example (i xs x y : PAM M) :
    noPredA (fPredA i xs) = 0 ∧ freeForA x y (fPredA i xs) = 1 :=
  ⟨noPredA_pred i xs, freeForA_pred x y i xs⟩

example (x K φ ψ : PAM M) :
    FormulaDepth.eval (fImpA φ ψ) = max (FormulaDepth.eval φ) (FormulaDepth.eval ψ) + 1 ∧
    relativizeWFA K (fAllA x φ) = fAllA x (fImpA (fMemA x K) (relativizeWFA K φ)) :=
  ⟨FormulaDepth.eval_imp φ ψ, relativizeWFA_all K x φ⟩

-- The guarded traversal must pass exactly K to the body, with no lookup for the binder.
example (L : PAM M → PAM M → PAM M → Prop) (x K φ r : PAM M) (hr : L φ K r) :
    (relKSpec M).Step L (fAllA x φ) K (fAllA x (fImpA (fWFA K x) r)) := by
  refine Or.inr (Or.inr ⟨fTagA_all _ _, r, ?_, ?_⟩)
  · rwa [fArg2A_all]
  · rw [fArg1A_all]

example (x K φ : PAM M) :
    relKA K (fAllA x φ) = fAllA x (fImpA (fWFA K x) (relKA K φ)) :=
  relKA_all K x φ

example (K v φ : PAM M) (hv : v < K) (hφ : freshVarA φ ≤ K) :
    hasBoundA v (relKA K φ) = hasBoundA v φ ∧ hasFreeA v (relKA K φ) = hasFreeA v φ :=
  ⟨relKA_hasBound hv φ, relKA_hasFree hv φ hφ⟩

example :
    let L := fun _ _ r : PAM M ↦ r = 0
    let c := fAllA 0 (fBotA M)
    let a := mPair (1 : PAM M) 0
    freeForStep L c a 0 ∧ noCapStep L c a 1 := by
  intro L c a
  constructor <;> refine .inr (.inr ⟨fTagA_all _ _, 0, rfl, ?_⟩) <;>
    simp [c, a, mUnpair_mPair, bEqA, bNotA, bAndA, bOrA, pne01, one_ne_zero_pam]
