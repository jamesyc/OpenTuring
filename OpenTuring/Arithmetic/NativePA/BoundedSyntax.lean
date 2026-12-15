module
public import OpenTuring.Arithmetic.NativePA.Model
public import OpenTuring.ClassicalProof.Arithmetic.Translation
public import OpenTuring.Arithmetic.Model.PA.Foundation
public import Mathlib.Tactic.FinCases

/-! Closed arithmetic sentences pass between the bounded and Foundation
syntaxes through the existing named-variable translation. The model bridge
is an actual arithmetic-structure isomorphism, including successor. -/
@[expose] public section
namespace OpenTuring.Arithmetic.NativePA
open _root_.FirstOrder _root_.FirstOrder.Language
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.Arithmetic.Model OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Translation

def ofBoundedSentence (p : L_arith.Sentence) : ArithmeticSentence :=
  translateFormula (fun _ => .func Language.ORing.Func.zero Fin.elim0) (bfToPA p)

theorem ofBoundedSentence_eval {V : Type u} [ORingStructure V] (p : L_arith.Sentence) :
    letI := arithmeticStructure V
    V↓[ℒₒᵣ] ⊧ ofBoundedSentence p ↔ PAM V ⊨ p := by
  let := arithmeticStructure V
  let values : Nat → PAM V := fun _ => ⟨0⟩
  have named := formula_eval (bfToPA p)
    (fun _ => (.func Language.ORing.Func.zero Fin.elim0 : ArithmeticSemiterm Empty 0))
    (Empty.elim : Empty → V) (Fin.elim0 : Fin 0 → V)
  have raw := PAM.holdsIn_iff_raw values (bfToPA p)
  have bounded := holdsIn_bfToPA p values default (fun i => i.elim0)
  exact named.trans (raw.symm.trans bounded)

variable {A : Type u} [L_arith.Structure A] [Fact (A ⊨ OpenTuring.Arithmetic.Model.PA)]
local instance : PAStructure (OrderedCarrier A) := arithmeticStructure (OrderedCarrier A)

def orderedNativeEquiv : _root_.FirstOrder.Language.Equiv L_arith (PAM (OrderedCarrier A)) A where
  toFun x := x.raw.raw
  invFun x := ⟨⟨x⟩⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_fun' f values := by
    cases f with
    | zero =>
      change zeroA A = _
      unfold zeroA
      congr 1
      ext i
      exact i.elim0
    | succ =>
      change ((values 0).raw+1).raw = _
      rw [OrderedCarrier.raw_succ]
      unfold succA
      congr 1
      ext i
      fin_cases i
      rfl
    | add =>
      change addA A (values 0).raw.raw (values 1).raw.raw = _
      unfold addA
      congr 1
      ext i
      fin_cases i <;> rfl
    | mul =>
      change mulA A (values 0).raw.raw (values 1).raw.raw = _
      unfold mulA
      congr 1
      ext i
      fin_cases i <;> rfl
  map_rel' r _ := Empty.elim r

theorem ofBoundedSentence_ordered (p : L_arith.Sentence) :
    (OrderedCarrier A)↓[ℒₒᵣ] ⊧ ofBoundedSentence p ↔ A ⊨ p :=
  (ofBoundedSentence_eval p).trans
    (_root_.FirstOrder.Language.StrongHomClass.realize_sentence orderedNativeEquiv p)

end OpenTuring.Arithmetic.NativePA
