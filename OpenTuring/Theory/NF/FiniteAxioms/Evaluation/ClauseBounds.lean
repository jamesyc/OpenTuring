module
public import OpenTuring.Theory.NF.FiniteAxioms.NumericalSyntax
public import OpenTuring.Encoding.Pairing.Square.Tags

/-! Readback of the literal finite-bank bounds. Syntactic support
membership yields the bound on the exact internal numerical atom, with
the same term-code interpretation for the core and optional clauses. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.ClauseBounds
open FFL FFL.FirstOrder
open OpenTuring.Encoding.Pairing.Square
open scoped FFL.FirstOrder.Arithmetic

variable {A : Type} [ORingStructure A]

def code (numbers : Fin 4 → A) (term : Syntax.Term) : A :=
  term.val (s := structureOf (Numerical.signature (fun _ : A => False))) numbers Empty.elim

@[simp] theorem code_zero (numbers : Fin 4 → A) : code numbers Syntax.z = 0 := rfl
@[simp] theorem code_x (numbers : Fin 4 → A) : code numbers Syntax.x = numbers 0 := rfl
@[simp] theorem code_y (numbers : Fin 4 → A) : code numbers Syntax.y = numbers 1 := rfl
@[simp] theorem code_p (numbers : Fin 4 → A) : code numbers Syntax.p = numbers 2 := rfl
@[simp] theorem code_q (numbers : Fin 4 → A) : code numbers Syntax.q = numbers 3 := rfl
@[simp] theorem code_binary (numbers : Fin 4 → A) (tag : Fin 32) (first second : Syntax.Term) :
    code numbers (Syntax.f tag first second) = Numerical.binaryValue tag (code numbers first) (code numbers second) := rfl

theorem code_truth_independent (numbers : Fin 4 → A) (truth : A → Prop) (term : Syntax.Term) :
    term.val (s := structureOf (Numerical.signature truth)) numbers Empty.elim = code numbers term := by
  exact (Numerical.term_value truth term numbers Empty.elim).symm.trans
    (Numerical.term_value (fun _ : A => False) term numbers Empty.elim)

theorem member_code (numbers : Fin 4 → A) (first second : Syntax.Term) :
    (Numerical.atomTerm .member ![first,second]).val numbers Empty.elim =
      Tags.evenCode (code numbers first) (code numbers second) :=
  Numerical.atomTerm_value (fun _ : A => False) .member ![first,second] numbers Empty.elim

theorem equal_code (numbers : Fin 4 → A) (first second : Syntax.Term) :
    (Numerical.atomTerm .equal ![first,second]).val numbers Empty.elim =
      Tags.oddCode (code numbers first) (code numbers second) :=
  Numerical.atomTerm_value (fun _ : A => False) .equal ![first,second] numbers Empty.elim

def Below (clause : Clause) (numbers : Fin 4 → A) (cutoff : A) : Prop :=
  ∀ atom ∈ Numerical.support clause, atom.val numbers Empty.elim < cutoff

theorem member_bound {clause : Clause} {numbers : Fin 4 → A} {cutoff : A}
    (bounded : Below clause numbers cutoff) (first second : Syntax.Term)
    (included : Numerical.atomTerm .member ![first,second] ∈ Numerical.support clause) :
    Tags.evenCode (code numbers first) (code numbers second) < cutoff := by
  rw [←member_code numbers first second]
  exact bounded _ included

theorem equal_bound {clause : Clause} {numbers : Fin 4 → A} {cutoff : A}
    (bounded : Below clause numbers cutoff) (first second : Syntax.Term)
    (included : Numerical.atomTerm .equal ![first,second] ∈ Numerical.support clause) :
    Tags.oddCode (code numbers first) (code numbers second) < cutoff := by
  rw [←equal_code numbers first second]
  exact bounded _ included

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.ClauseBounds
