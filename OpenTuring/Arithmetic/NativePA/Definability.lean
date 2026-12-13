module
public import OpenTuring.Arithmetic.NativePA.Model
public import OpenTuring.ClassicalProof.Arithmetic.Translation
public import OpenTuring.FirstOrder.Definability
public import Foundation.FirstOrder.Tarski.Definability
@[expose] public section
open OpenTuring.ClassicalProof.Arithmetic.Translation

namespace OpenTuring.Arithmetic.NativePA
open OpenTuring.FirstOrder
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.ClassicalProof OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.Arithmetic.Model

variable {V : Type*} [ORingStructure V]
local instance : PAStructure V := arithmeticStructure V

private theorem named_definable {n : Nat} (φ : PAFormula)
    (terms : Nat → ArithmeticSemiterm Nat n) (parameters : Nat → V) :
    FFL.FirstOrder.Language.Definable ℒₒᵣ (fun v : Fin n → V =>
      PAFormula.HoldsIn (fun i => (⟨(terms i).val v parameters⟩ : PAM V)) φ) := by
  refine ⟨(Rew.rewriteMap parameters) ▹ translateFormula terms φ,?_⟩
  intro v
  simp only [Semiformula.eval_rewriteMap]
  exact (formula_eval φ terms parameters v).trans
    (PAM.holdsIn_iff_raw _ φ).symm

/-- Finite-arity definability survives the named-PA/Foundation carrier bridge.
The conversion only requires an arithmetic structure, without an induction axiom. -/
theorem definable_raw {n : Nat} {P : (Fin n → PAM V) → Prop}
    (defined : FiniteDefinable L_arith (PAM V) P) :
    FFL.FirstOrder.Language.Definable ℒₒᵣ (fun xs : Fin n → V => P (fun i => ⟨xs i⟩)) := by
  obtain ⟨k, ps, φ, eqv⟩ := defined
  let parameters (i : Nat) : V := if h : i < k then (ps ⟨i, h⟩).raw else 0
  let terms (i : Nat) : ArithmeticSemiterm Nat n :=
    if param : i < k then &i
    else if bound : i - k < n then #(⟨i - k, bound⟩ : Fin n) else &i
  apply (named_definable (bfToPA φ) terms parameters).of_iff
  intro xs
  rw [eqv]
  symm
  apply holdsIn_bfToPA
  intro i
  apply PAM.ext
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [terms, parameters, j.isLt]
  · simp [terms, parameters, j.isLt]

/-- Transfer arbitrary finite-arity function graphs, moving the final output
coordinate to Foundation's initial output coordinate. -/
theorem function_raw {n : Nat} {f : (Fin n → PAM V) → PAM V}
    (defined : FiniteDefinableFunction L_arith (PAM V) f) :
    FFL.FirstOrder.Language.DefinableFunction ℒₒᵣ (fun xs : Fin n → V => (f (fun i => ⟨xs i⟩)).raw) := by
  have graph := (definable_raw defined).retraction
    (Fin.snoc (fun i : Fin n => i.succ) 0 : Fin (n + 1) → Fin (n + 1))
  refine graph.of_iff fun xs => ?_
  have args :
      Fin.init (fun i : Fin (n + 1) =>
        (⟨xs (Fin.snoc (α := fun _ => Fin (n + 1)) (fun j : Fin n => j.succ) 0 i)⟩ : PAM V)) =
      (fun i : Fin n => (⟨xs i.succ⟩ : PAM V)) := by
    funext i
    change (⟨xs (Fin.snoc (α := fun _ => Fin (n + 1)) (fun j : Fin n => j.succ) 0 i.castSucc)⟩ : PAM V) = _
    rw [Fin.snoc_castSucc]
  simp only [args, Fin.snoc_last, PAM.ext_iff, eq_comm]

end OpenTuring.Arithmetic.NativePA
