module
public import I3_276.Compatibility.Logic
public import OpenTuring.Theory.I3.ArithmeticSoundness

open OpenTuring.Logic.Membership
@[expose] public section

namespace I3_276.Compatibility.toStatement

open OpenTuring.Arithmetic.Syntax (ArithTerm SigmaFormula)

def term : ArithTerm → PalomarI3380.Logic.ArithTerm :=
  OpenTuring.Arithmetic.Syntax.ArithTerm.fold ⟨.zero, .one, .var, .add, .mul⟩

def sigma : SigmaFormula → PalomarI3380.Logic.SigmaFormula :=
  OpenTuring.Arithmetic.Syntax.SigmaFormula.fold term ⟨.atom, .conj, .disj, .exists_, .forallLt⟩

@[simp] theorem term_bound (t : ArithTerm) (n : Nat) : (term t).bound n ↔ t.bound n := by
  induction t <;> simp_all only [term, ArithTerm.fold, ArithTerm.bound, PalomarI3380.Logic.ArithTerm.bound]

@[simp] theorem sigma_bound (φ : SigmaFormula) (n : Nat) : (sigma φ).bound n ↔ φ.bound n := by
  induction φ generalizing n <;>
    simp_all only [sigma, SigmaFormula.fold, SigmaFormula.bound, PalomarI3380.Logic.SigmaFormula.bound, term_bound]

@[simp] theorem term_value (t : ArithTerm) (env : Nat → Nat) :
    (term t).natValue env = t.value env := by
  induction t <;> simp_all only [term, ArithTerm.fold, PalomarI3380.Logic.ArithTerm.natValue,
    PalomarI3380.Logic.ArithTerm.value, ArithTerm.value]

@[simp] theorem sigma_value (φ : SigmaFormula) (env : Nat → Nat) :
    (sigma φ).natEval env ↔ φ.value env := by
  induction φ generalizing env <;>
    simp_all only [sigma, SigmaFormula.fold, PalomarI3380.Logic.SigmaFormula.natEval,
      PalomarI3380.Logic.SigmaFormula.value, SigmaFormula.value, term_value]
  all_goals rfl

@[simp] theorem term_graph {V : Type} (E : V → V → Prop) (t : ArithTerm) (env : Nat → V) (v : V) :
    (term t).graph E env v ↔ t.graph E env v := by
  induction t generalizing v <;>
    simp_all only [term, ArithTerm.fold, PalomarI3380.Logic.ArithTerm.graph, ArithTerm.graph]
  all_goals rfl

@[simp] theorem sigma_internalEval {V : Type} (E : V → V → Prop) (φ : SigmaFormula) (env : Nat → V) :
    (sigma φ).internalEval E env ↔ φ.internalEval E env := by
  induction φ generalizing env <;>
    simp_all only [sigma, SigmaFormula.fold, PalomarI3380.Logic.SigmaFormula.internalEval, SigmaFormula.internalEval, term_graph]
  all_goals rfl

theorem arithmeticSound (h : PalomarI3380.Logic.ArithmeticSigma1Sound) :
    OpenTuring.Theory.I3.ArithmeticSigma1Sound.{0} := by
  intro φ hφ ψ meaning hψ env
  apply (sigma_value φ env).mp
  apply h (sigma φ) ((sigma_bound φ 0).mpr hφ) (formula ψ) ?_ (provable hψ)
  refine ⟨(bound ψ 0).mpr meaning.1, ?_⟩
  intro V E nonempty model s values hvalues
  exact (eval E ψ s).trans ((meaning.2 V E nonempty ((model_iff E).mp model) s (fun i => ⟨values i, hvalues i⟩)).trans
    (sigma_internalEval E φ values).symm)

end I3_276.Compatibility.toStatement
