module
public import OpenTuring.FirstOrder.InternalBooleanEvaluation.Support
public import OpenTuring.FirstOrder.InternalTermEvaluation.Quotes

/-! Grounding atomic keys by a definable numerical term algebra. Closed
instances may contain arbitrary internal term codes. All free parameters
receive one fixed numeral, which makes the resulting keys shift invariant. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalBooleanEvaluation.AtomicKey
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.InternalTermEvaluation
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable (a : AtomicKey L V) (algebra : Algebra V) (default : Nat)

noncomputable def groundingGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “out arity symbol arguments. ∃ values,
    !(algebra.evalVecGraph L) values arity 0 ↑default arguments ∧ !a.graph out arity symbol values”

noncomputable def grounded : AtomicKey L V where
  key arity symbol arguments := a.key arity symbol (algebra.evalVec L arity 0 (default : V) arguments)
  graph := a.groundingGraph algebra default
  defined := .mk fun v => by
    simp [groundingGraph,numeral_eq_natCast]
    exact a.defined.defined ![v 0,v 1,v 2,algebra.evalVec L (v 1) 0 (default : V) (v 3)]

theorem grounded_shift : (a.grounded algebra default).ShiftInvariant := by
  intro arity symbol arguments _ formed
  change a.key arity symbol (algebra.evalVec L arity 0 (default : V) (termShiftVec L arity arguments)) = _
  rw [algebra.evalVec_shift 0 (default : V) formed]
  rfl

local instance (arity : Nat) : GödelQuote (L.Rel arity) V :=
  Bootstrapping.gödelQuoteRel (L := L) arity

theorem grounded_substitution (source : Tarski.Structure L V)
    (compatible : algebra.Compatible source) {n k : Nat} (symbol : L.Rel k)
    (terms : Fin k → ClosedSemiterm L n) (arguments : Fin n → Bootstrapping.Term V L) :
    (a.grounded algebra default).key (k : V) ⌜symbol⌝
        (SemitermVec.val (fun i => (⌜terms i⌝ : Bootstrapping.Semiterm V L n).subst arguments)) =
      a.key (k : V) ⌜symbol⌝ (matrixToVec (fun i =>
        (terms i).val (s := source) (fun j => algebra.eval L 0 (default : V) (arguments j).val) Empty.elim)) := by
  change a.key (k : V) ⌜symbol⌝ (algebra.evalVec L (k : V) 0 (default : V) _) = _
  rw [algebra.evalVec_typed]
  congr 1
  apply congrArg matrixToVec
  funext i
  change algebra.eval L 0 (default : V) (termSubst L (SemitermVec.val arguments) (⌜terms i⌝ : V)) = _
  have formed : IsSemiterm L (n : V) (⌜terms i⌝ : V) := by
    simpa only [FFL.FirstOrder.Semiterm.empty_quote_eq] using
      (⌜terms i⌝ : Bootstrapping.Semiterm V L n).isSemiterm
  rw [algebra.eval_subst 0 (default : V) formed
    (SemitermVec.isSemitermVec arguments),algebra.evalVec_typed]
  exact algebra.eval_quote_closed source compatible (terms i) _ (default : V)

end OpenTuring.FirstOrder.InternalBooleanEvaluation.AtomicKey
