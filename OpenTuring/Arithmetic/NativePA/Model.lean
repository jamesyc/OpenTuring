module
public import Foundation.FirstOrder.Arithmetic.PeanoMinus.Basic
public import Foundation.FirstOrder.Arithmetic.Schemata
public import OpenTuring.ClassicalProof.Arithmetic.Syntax
@[expose] public section

namespace OpenTuring.Arithmetic.NativePA

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.ClassicalProof OpenTuring.ClassicalProof.Arithmetic

/-- Interpret named-variable arithmetic on the same Foundation
carrier. The successor convention in the Foundation language is x + 1. -/
@[instance_reducible]
def arithmeticStructure (V : Type*) [ORingStructure V] : PAStructure V :=
  ⟨0,(· + 1),(· + ·),(· * ·)⟩

/-! The parameter type may be empty for a closed sentence or inhabited for
an induction instance with free parameters. -/
variable {ξ : Type*}

def translateTerm {n : Nat} (terms : Nat → ArithmeticSemiterm ξ n) :
    PATerm → ArithmeticSemiterm ξ n
  | .var x => terms x
  | .zero => .func Language.Zero.zero Fin.elim0
  | .succ t => .func Language.Add.add ![translateTerm terms t,.func Language.One.one Fin.elim0]
  | .add a b => .func Language.Add.add ![translateTerm terms a,translateTerm terms b]
  | .mul a b => .func Language.Mul.mul ![translateTerm terms a,translateTerm terms b]

def extend {n : Nat} (terms : Nat → ArithmeticSemiterm ξ n) (x : Nat) :
    Nat → ArithmeticSemiterm ξ (n + 1) :=
  fun i => if i = x then #0 else Rew.bShift (terms i)

def translateFormula : {n : Nat} → (Nat → ArithmeticSemiterm ξ n) →
    PAFormula → ArithmeticSemiformula ξ n
  | _, _, .bot => ⊥
  | _, v, .eq a b => .rel Language.Eq.eq ![translateTerm v a,translateTerm v b]
  | _, v, .and a b => translateFormula v a ⋏ translateFormula v b
  | _, v, .or a b => translateFormula v a ⋎ translateFormula v b
  | _, v, .imp a b => translateFormula v a 🡒 translateFormula v b
  | _, v, .all x p => ∀¹ translateFormula (extend v x) p
  | _, v, .ex x p => ∃¹ translateFormula (extend v x) p

section Model

variable {V : Type*} [ORingStructure V]
local instance : PAStructure V := arithmeticStructure V

theorem term_eval {n : Nat} (t : PATerm) (terms : Nat → ArithmeticSemiterm ξ n)
    (parameters : ξ → V) (args : Fin n → V) :
    (translateTerm terms t).val args parameters = PATerm.evalIn (fun i => (terms i).val args parameters) t := by
  induction t <;> simp [translateTerm,PATerm.evalIn,Semiterm.val_func, *] <;> rfl

private theorem extend_eval {n : Nat} (terms : Nat → ArithmeticSemiterm ξ n)
    (parameters : ξ → V) (args : Fin n → V) (x : Nat) (a : V) :
    (fun i => (extend terms x i).val (a :> args) parameters) =
      Function.update (fun i => (terms i).val args parameters) x a := by
  funext i
  by_cases same : i = x
  · subst i
    simp [extend]
  · simp [extend,same]

theorem formula_eval {n : Nat} (p : PAFormula) (terms : Nat → ArithmeticSemiterm ξ n)
    (parameters : ξ → V) (args : Fin n → V) :
    (translateFormula terms p).Eval args parameters ↔
      PAFormula.HoldsIn (fun i => (terms i).val args parameters) p := by
  induction p generalizing n with
  | bot => simp [translateFormula,PAFormula.HoldsIn]
  | eq => simp [translateFormula,PAFormula.HoldsIn,Semiformula.eval_rel,term_eval]
  | and | or | imp => simp [translateFormula,PAFormula.HoldsIn, *]
  | all x p ih =>
    simp only [translateFormula,PAFormula.HoldsIn,Semiformula.eval_all]
    apply forall_congr'
    intro a
    rw [ih,extend_eval]
  | ex x p ih =>
    simp only [translateFormula,PAFormula.HoldsIn,Semiformula.eval_ex]
    apply exists_congr
    intro a
    rw [ih,extend_eval]

/-- Every Foundation PA model supplies the named-formula Peano axioms, including
the entire named-formula induction scheme. -/
theorem model [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] : PAModel V := by
  refine {
    succ_ne_zero := ?_
    succ_inj := ?_
    add_zero := ?_
    add_succ := ?_
    mul_zero := ?_
    mul_succ := ?_
    ind := ?_ }
  · intro a
    change a + 1 ≠ 0
    exact ne_of_gt (lt_of_le_of_lt (Arithmetic.zero_le a) (lt_add_of_pos_right a Arithmetic.zero_lt_one))
  · intro a b h
    change a + 1 = b + 1 at h
    exact add_right_cancel h
  · intro a
    exact add_zero a
  · intro a b
    exact (add_assoc a b 1).symm
  · intro a
    exact mul_zero a
  · intro a b
    change a * (b + 1) = a * b + a
    rw [mul_add,mul_one]
  · intro x p _ v zero step
    let env (i : Nat) : ArithmeticSemiterm Nat 1 := if i = x then #0 else &i
    have read (a : V) :
        (translateFormula env p).Eval ![a] v ↔ PAFormula.HoldsIn (Function.update v x a) p := by
      have same : (fun i => (env i).val ![a] v) = Function.update v x a := by
        funext i
        by_cases eq : i = x <;> simp [env,eq]
      exact (formula_eval p env v ![a]).trans (by rw [same])
    let : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (fun _ => True) :=
      ⟨fun p hp => Theory.models (T := 𝗣𝗔) V (Or.inr hp)⟩
    exact InductionScheme.succ_induction (C := fun _ => True)
      ⟨v,translateFormula env p,trivial,fun a => (read a).symm⟩ zero step

end Model
end OpenTuring.Arithmetic.NativePA
