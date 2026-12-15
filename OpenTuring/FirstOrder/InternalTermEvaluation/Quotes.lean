module
public import OpenTuring.FirstOrder.InternalTermEvaluation.Laws
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Coding
public import Foundation.FirstOrder.Tarski.Basic

/-! Quoted finite terms agree with ordinary evaluation in the same algebra. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalTermEvaluation.Algebra
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable (algebra : Algebra V)

theorem evalVec_typed {k n : Nat} (values : Bootstrapping.SemitermVec V L k n)
    (bounds default : V) :
    algebra.evalVec L (k : V) bounds default values.val =
      matrixToVec (fun i => algebra.eval L bounds default (values i).val) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Nat.cast_add,Nat.cast_one,SemitermVec.val_succ,matrixToVec_succ]
    rw [algebra.evalVec_cons (Matrix.vecHead values).isUTerm
        (SemitermVec.isUTermVec (Matrix.vecTail values)),
      ih (Matrix.vecTail values)]
    rfl

/-- Agreement on each function symbol is enough to identify quoted evaluation
with the ordinary semantic term evaluator. -/
def Compatible (source : Tarski.Structure L V) : Prop :=
  ∀ {k : Nat} (symbol : L.Func k) (values : Fin k → V),
    algebra.operation (k : V) ⌜symbol⌝ (matrixToVec values) = source.func symbol values

theorem eval_quote (source : Tarski.Structure L V) (compatible : algebra.Compatible source)
    {n : Nat} (t : SyntacticSemiterm L n) (bounds : Fin n → V) (default : V) :
    algebra.eval L (matrixToVec bounds) default (⌜t⌝ : V) =
      t.val (s := source) bounds (fun _ => default) := by
  induction t with
  | bvar i => simp
  | fvar x => simp
  | func symbol arguments ih =>
    rw [FFL.FirstOrder.Semiterm.quote_func,
      algebra.eval_func _ _ (by simp) (by simp),algebra.evalVec_typed,compatible]
    change source.func symbol (fun i => _) = source.func symbol (fun i => _)
    congr 1
    exact funext ih

theorem eval_quote_closed (source : Tarski.Structure L V) (compatible : algebra.Compatible source)
    {n : Nat} (t : ClosedSemiterm L n) (bounds : Fin n → V) (default : V) :
    algebra.eval L (matrixToVec bounds) default (⌜t⌝ : V) =
      t.val (s := source) bounds Empty.elim := by
  have h := algebra.eval_quote source compatible
    (Rew.emb t : SyntacticSemiterm L n) bounds default
  simp only [FFL.FirstOrder.Semiterm.empty_quote_def,FFL.FirstOrder.Semiterm.val_emb] at h ⊢
  convert h using 1
  congr 1
  funext x
  exact Empty.elim x

end OpenTuring.FirstOrder.InternalTermEvaluation.Algebra
