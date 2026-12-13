module
public import Berkeley_279.Source.Data
public import OpenTuring.Calculus.CGB2.BeforeAX.Completeness
open OpenTuring.Encoding.Pairing

@[expose] public section

namespace Berkeley_279.Source
open OpenTuring.Calculus.CGB2 OpenTuring.Calculus.CGB2.Emitter

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def initialSymbolic : Registers Expr := ⟨.input 0, .input 1⟩

def expectedSymbolic : Registers Expr :=
  ⟨(Formula.expr axiom4),
    pairExpr (Formula.expr axiom3) (pairExpr (Formula.expr axiom2)
      (pairExpr (Formula.expr axiom1) (pairExpr (.input 0) (.input 1))))⟩

/-- This finite equality checks symbolic terms, never enormous numeric codes. -/
theorem symbolic_output : symbolic operations initialSymbolic = expectedSymbolic := by
  decide +kernel

theorem operation_count : operations.length = 877 := by decide +kernel
theorem push_count : (operations.filter (· == .push)).length = 142 := by decide +kernel
theorem implication_count : (operations.filter (· == .imp)).length = 138 := by decide +kernel
theorem increment_count : (operations.filter (· == .inc)).length = 597 := by decide +kernel

/-- Exact all-natural-register effect of the supplied abstract macro word.
The physical implementation of its push and implication ports is deliberately
not assumed by this theorem. -/
theorem emitter_output (t w : Nat) :
    execute operations ⟨t, w⟩ =
      ⟨axiom4.code, Cantor.pair axiom3.code
        (Cantor.pair axiom2.code (Cantor.pair axiom1.code (Cantor.pair t w)))⟩ := by
  let ρ : Nat → Nat := fun i => if i = 0 then t else w
  have h := symbolic_sound ρ operations initialSymbolic
  rw [symbolic_output] at h
  simpa only [expectedSymbolic, initialSymbolic, Registers.evaluate,
    eval_pairExpr, Formula.eval_expr, Expr.eval, ρ, ite_true,
    ite_eq_right (by decide : ¬(1 : Nat) = 0)] using h.symm

def extraAxioms : AxiomPrefix Nat :=
  ⟨[axiom4.code, axiom3.code, axiom2.code, axiom1.code]⟩

/-- The source prefix agrees with the modified calculus, preserving arbitrary
old parameters. This connects the two abstract interfaces. -/
theorem emitter_is_prepend (t w d h : Nat) :
    let result := execute operations ⟨t, w⟩
    (⟨result.top, result.stack, d, h⟩ : (Memory Nat)) =
      (prepare nativeOperations) extraAxioms ⟨t, w, d, h⟩ := by
  rw [emitter_output]
  rfl

/-- The first literal axiom cannot match an implication with zero consequent. -/
theorem first_noncollision : axiom1.code ≠ cI axiom2.code 0 := by
  change axiom1.code ≠ cI axiom2.code 0
  apply BeforeAX.implication_positive_noncollision
  exact Formula.code_positive _

/-- The original four-entry reset word, retained exactly for this emitter. -/
def pushWord : List (Command Nat) :=
  [.ax 0 0 0, .shift, .shift, .shift, .shift, .shift, .shift, .shift, .shift, .shift, .mp 0]

def popWord : List (Command Nat) := pushWord ++ [.shift, .shift]

theorem pushWord_eq_generic :
    pushWord = (BeforeAX.Reset.ofSuffix (E := extraAxioms)
      [axiom4.code, axiom3.code] axiom2.code axiom1.code rfl first_noncollision).word := rfl

theorem literal_push_correct (t w d h : Nat) :
    RunsToOrHalts nativeOperations extraAxioms pushWord
      ⟨t, w, d, h⟩ ⟨0, Cantor.pair t w, 0, 0⟩ :=
  (BeforeAX.Reset.ofSuffix [axiom4.code, axiom3.code] axiom2.code axiom1.code
    rfl first_noncollision).runs t w d h

def reset : BeforeAX.Reset extraAxioms where
  word := pushWord
  runs := literal_push_correct

theorem literal_pop_correct (t x w d h : Nat) :
    RunsToOrHalts nativeOperations extraAxioms popWord
      ⟨t, Cantor.pair x w, d, h⟩ ⟨t, w, 0, x⟩ :=
  RunsToOrHalts.append (literal_push_correct t (Cantor.pair x w) d h)
    (BeforeAX.tailOk_shift_step (BeforeAX.tailOk_shift_step (RunsToOrHalts.nil _)))

theorem literal_search_sound :
    BeforeAX.EnumeratorHalts extraAxioms →
      BeforeAX.Inconsistent extraAxioms :=
  BeforeAX.inconsistent_of_enumeratorHalts

/-- Full adequacy of the modified abstract proof search for these exact four
axioms. This is not yet a statement about the 279-state transition table. -/
theorem literal_search_iff_inconsistent :
    BeforeAX.EnumeratorHalts extraAxioms ↔
      BeforeAX.Inconsistent extraAxioms :=
  BeforeAX.enumeratorHalts_iff_inconsistent reset

theorem literal_search_nonhalting_iff_consistent :
    (¬ BeforeAX.EnumeratorHalts extraAxioms) ↔
      BeforeAX.Consistent extraAxioms :=
  BeforeAX.enumerator_nonhalting_iff_consistent reset

theorem graph_axiom_has_no_free_labels : axiom4.free = [] := by decide +kernel

end Berkeley_279.Source
