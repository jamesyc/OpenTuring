module
public import OpenTuring.Machine.Binary.Terminal.Enumeration
public import OpenTuring.Machine.Binary.Terminal.Projection
public import OpenTuring.Logic.BinaryHaltingFormula.Syntax
public import OpenTuring.Arithmetic.Model.BinaryHistory.Syntax
public import OpenTuring.SetTheory.Arithmetic.OmegaPresentation.Syntax

/-! Closed numerical bounds for binary machines. Building these sentences
does not require a set model, PA execution proofs, or a choice principle. -/

@[expose] public section
namespace OpenTuring.SetTheory.Arithmetic
open OpenTuring.Logic.Membership OpenTuring.Machine.Binary.Terminal
open OpenTuring.Arithmetic.Model.BinaryHistory

variable {n : Nat} [NeZero n]

/-- Interpret the arithmetic bound in the internal naturals. Native time
includes the transition to the terminal state. -/
def boundedHalt (M : TM n) (b : Nat) : Sentence :=
  OmegaPresentation.formulaGraph Fin.elim0 (haltsWithin M b)

/-- The antecedent sees the missing row just before the terminal move.
Keep the unary antecedent of the published numerical bounds: padding
and the independence witness use that exact formula, not just its truth. -/
def machineBound (M : TM n) (b : Nat) : Sentence :=
  .implies (binaryHaltingSentenceUnary (.fin n) M.partialTable 0) (boundedHalt M b)

/-- One finite conjunction for each external state count and time bound. -/
noncomputable def upperBound (n : Nat) [NeZero n] (b : Nat) : Sentence :=
  .everyOf (TM.tables n) (fun M => machineBound M b)

theorem reads_upperBound (n : Nat) [NeZero n] (b : Nat) {V : Type u}
    (E : V → V → Prop) (s : Nat → V) :
    eval E (upperBound n b).formula s ↔ ∀ M : TM n, eval E (machineBound M b).formula s := by
  rw [upperBound, ScopedFormula.eval_formula_everyOf]
  exact ⟨fun h M => h M (TM.mem_tables M), fun h M _ => h M⟩

end OpenTuring.SetTheory.Arithmetic
