module
public import Berkeley_279.Search.ArithmeticEmitter
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Words

@[expose] public section
open OpenTuring.Calculus.CGB2

namespace Berkeley_279.Source
open FirstOrder FirstOrder.Language OpenTuring.Arithmetic.Model
open OpenTuring.Calculus.CGB2.Emitter

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem extraAxiomsA_quote :
    (extraAxiomsA (A := A)).entries = extraAxioms.entries.map (ofNatA A) := by
  simp only [extraAxiomsA, extraAxioms, List.map_cons, List.map_nil, evalA_formula_ofNat hPA]

/-- The exact first literal axiom never triggers the reset macro's MP branch,
also in nonstandard PA models. Quotation avoids evaluating its large code. -/
theorem first_noncollisionA :
    (Formula.expr axiom1).evalA (fun _ => zeroA A) ≠
      cISwA A ((Formula.expr axiom2).evalA (fun _ => zeroA A)) (zeroA A) := by
  change (Formula.expr axiom1).evalA (fun _ => zeroA A) ≠
    cISwA A ((Formula.expr axiom2).evalA (fun _ => zeroA A)) (ofNatA A 0)
  rw [evalA_formula_ofNat hPA, evalA_formula_ofNat hPA, implication_ofNat hPA]
  exact fun same => first_noncollision (pa_ofNat_inj hPA same)

/-- The original model-valued reset word for the four literal formulas. -/
noncomputable def pushWordA (tail : A) : A :=
  (consCommand (arithmeticOperations A)) (.ax (zeroA A) (ofNatA A 1) (zeroA A))
    ((shiftWord (arithmeticOperations A)) 9 ((consCommand (arithmeticOperations A)) (.mp (zeroA A)) tail))

noncomputable def resetA : OpenTuring.Calculus.CGB2.BeforeAX.Internal.Reset (extraAxiomsA (A := A)) :=
  OpenTuring.Calculus.CGB2.BeforeAX.Internal.Reset.ofSuffix hPA
    [(Formula.expr axiom4).evalA (fun _ => zeroA A), (Formula.expr axiom3).evalA (fun _ => zeroA A)]
    ((Formula.expr axiom2).evalA (fun _ => zeroA A))
    ((Formula.expr axiom1).evalA (fun _ => zeroA A)) rfl (first_noncollisionA hPA)

theorem pushWordA_eq_generic (tail : A) : pushWordA tail = (resetA hPA).push tail := rfl

end Berkeley_279.Source
