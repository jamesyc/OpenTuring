module
public import Berkeley_279.PublishedStatement
public import Berkeley_279.Proof.Independence

/-!
# Preservation of the original B279 statements

The historical definitions live only in the machine package. Each equality or
equivalence below compares the original predicate body with the current body;
it is independent of Comparator's treatment of configured definition holes.
-/

@[expose] public section
open OpenTuring.Arithmetic.Syntax
namespace Berkeley_279.Published

open OpenTuring.Logic.Membership OpenTuring.Logic.FirstOrder

theorem machine_eq : Machine.machine = Berkeley_279.Machine.machine := rfl

theorem berkeleyAxiom_eq : Berkeley.berkeleyAxiom = OpenTuring.Theory.Berkeley.berkeleyAxiom := rfl

theorem axiom_eq : Theory.Axiom = Berkeley_279.Theory.Axiom := rfl

theorem haltingSentence_eq : Statement.haltingSentence = Berkeley_279.haltingSentence := rfl

theorem representsArithmetic_iff (phi : SigmaFormula) (sentence : Formula) :
    Theory.RepresentsArithmetic phi sentence ↔
      Berkeley_279.Theory.RepresentsArithmetic phi sentence := Iff.rfl

theorem arithmeticSigma1Sound_iff :
    Theory.ArithmeticSigma1Sound ↔ Berkeley_279.Theory.ArithmeticSigma1Sound := Iff.rfl

/-- The original exact runner and the generic runner visit the same states. -/
theorem run_eq_advance {format : OpenTuring.Machine.Packed.RowFormat}
    (machine : OpenTuring.Machine.Packed.Machine format) (n : Nat)
    (start : OpenTuring.Machine.Packed.Configuration) :
    Packed.run machine n start = OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step machine) start n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [Packed.run, OpenTuring.PartialRun.advance_succ_left]
    cases OpenTuring.Machine.Packed.step machine start with
    | none => rfl
    | some next => exact ih next

theorem haltsFrom_iff {format : OpenTuring.Machine.Packed.RowFormat}
    (machine : OpenTuring.Machine.Packed.Machine format) (start : OpenTuring.Machine.Packed.Configuration) :
    Packed.HaltsFrom machine start ↔ OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step machine) start := by
  simp only [Packed.HaltsFrom, OpenTuring.PartialRun.Halts, run_eq_advance]

theorem machineConsistencyGoal_iff :
    Statement.MachineConsistencyGoal ↔ Berkeley_279.MachineConsistencyGoal := by
  simp only [Statement.MachineConsistencyGoal, Berkeley_279.MachineConsistencyGoal, haltsFrom_iff]
  rfl

theorem independenceChallenge_iff :
    Statement.IndependenceChallenge ↔ Berkeley_279.IndependenceChallenge := by
  simp only [Statement.IndependenceChallenge, Berkeley_279.IndependenceChallenge, haltsFrom_iff]
  rfl

/-- The original literal-machine consistency conclusion. -/
theorem nonhalting_iff_consistency : Statement.MachineConsistencyGoal :=
  machineConsistencyGoal_iff.mpr Berkeley_279.nonhalting_iff_consistency

/-- Both original conclusions, with the original two hypothesis predicates. -/
theorem exactClaim : Statement.IndependenceChallenge :=
  independenceChallenge_iff.mpr Berkeley_279.exactClaim

end Berkeley_279.Published
