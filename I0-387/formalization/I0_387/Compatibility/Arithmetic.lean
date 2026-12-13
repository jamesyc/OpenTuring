module
public import I0_387.Compatibility.Machine
public import I0_387.Compatibility.StatementSyntax
public import I0_387.Machine
public import OpenTuring.Arithmetic.Offset.StandardRun
public import OpenTuring.SetTheory.Arithmetic.SigmaReading

open OpenTuring.Logic.Membership

@[expose] public section
namespace I0_387.Compatibility.Sigma

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- The public statement uses its own copies of the arithmetic constructors. -/
def publishedTerm : OpenTuring.Arithmetic.Syntax.ArithTerm → I0451.Standalone.ArithTerm :=
  OpenTuring.Arithmetic.Syntax.ArithTerm.fold ⟨.zero, .one, .var, .add, .mul⟩

def published : OpenTuring.Arithmetic.Syntax.SigmaFormula → I0451.Standalone.SigmaFormula :=
  OpenTuring.Arithmetic.Syntax.SigmaFormula.fold publishedTerm ⟨.atom, .conj, .disj, .exists_, .forallLt⟩

private theorem term_bound (t : OpenTuring.Arithmetic.Syntax.ArithTerm) (n : Nat) :
    (publishedTerm t).bound n ↔ t.bound n := by
  induction t with
  | zero | one | var => rfl
  | add _ _ ha hb | mul _ _ ha hb => exact and_congr ha hb

theorem published_bound (p : OpenTuring.Arithmetic.Syntax.SigmaFormula) (n : Nat) :
    (published p).bound n ↔ p.bound n := by
  induction p generalizing n with
  | atom a b => exact and_congr (term_bound a n) (term_bound b n)
  | conj _ _ hp hq | disj _ _ hp hq => exact and_congr (hp n) (hq n)
  | exists_ _ hp => exact hp (n+1)
  | forallLt t _ hp => exact and_congr (term_bound t n) (hp (n+1))

private theorem term_nat (t : OpenTuring.Arithmetic.Syntax.ArithTerm) (s : Nat → Nat) :
    (publishedTerm t).natValue s = t.value s := by
  induction t with
  | zero | one | var => rfl
  | add _ _ ha hb => exact congrArg₂ (· + ·) ha hb
  | mul _ _ ha hb => exact congrArg₂ (· * ·) ha hb

private theorem push_eq {V : Type} (s : Nat → V) (x : V) :
    I0451.Standalone.pushValue s x = OpenTuring.Logic.Membership.pushValue s x := by
  funext i
  cases i <;> rfl

theorem published_nat (p : OpenTuring.Arithmetic.Syntax.SigmaFormula) (s : Nat → Nat) :
    (published p).natEval s ↔ p.value s := by
  induction p generalizing s with
  | atom a b eq pos =>
    simp [published, OpenTuring.Arithmetic.Syntax.SigmaFormula.fold, I0451.Standalone.SigmaFormula.natEval,
      OpenTuring.Arithmetic.Syntax.SigmaFormula.value,
      term_nat, OpenTuring.Arithmetic.Syntax.ArithTerm.value]
  | conj _ _ hp hq => exact and_congr (hp s) (hq s)
  | disj _ _ hp hq => exact or_congr (hp s) (hq s)
  | exists_ p hp =>
    exact exists_congr fun x => (hp (I0451.Standalone.pushValue s x)).trans
      (Iff.of_eq (congrArg p.value (push_eq s x)))
  | forallLt t p hp =>
    change (∀ x < (publishedTerm t).natValue s,
      (published p).natEval (I0451.Standalone.pushValue s x)) ↔
      ∀ x < t.value s, p.value (OpenTuring.Logic.Membership.pushValue s x)
    rw [term_nat]
    exact forall_congr' fun x => imp_congr_right fun _ =>
      (hp (I0451.Standalone.pushValue s x)).trans
        (Iff.of_eq (congrArg p.value (push_eq s x)))

private theorem term_graph {V : Type} (E : V → V → Prop)
    (t : OpenTuring.Arithmetic.Syntax.ArithTerm) (s : Nat → V) (out : V) :
    (publishedTerm t).graph E s out ↔ t.graph E s out := by
  induction t generalizing out with
  | zero | one | var => rfl
  | add _ _ ha hb | mul _ _ ha hb =>
    exact exists_congr fun x => exists_congr fun y =>
      and_congr (ha x) (and_congr (hb y) Iff.rfl)

theorem published_internal {V : Type} (E : V → V → Prop)
    (p : OpenTuring.Arithmetic.Syntax.SigmaFormula) (s : Nat → V) :
    (published p).internalEval E s ↔ p.internalEval E s := by
  induction p generalizing s with
  | atom a b eq pos =>
    exact exists_congr fun x => exists_congr fun y =>
      and_congr (term_graph E a s x) (and_congr (term_graph E b s y) Iff.rfl)
  | conj _ _ hp hq => exact and_congr (hp s) (hq s)
  | disj _ _ hp hq => exact or_congr (hp s) (hq s)
  | exists_ p hp =>
    exact exists_congr fun x => and_congr Iff.rfl
      ((hp (I0451.Standalone.pushValue s x)).trans (by rw [push_eq]))
  | forallLt t p hp =>
    exact exists_congr fun b => and_congr (term_graph E t s b)
      (forall_congr' fun x => imp_congr_right fun _ => imp_congr_right fun _ =>
        (hp (I0451.Standalone.pushValue s x)).trans (by rw [push_eq]))

end I0_387.Compatibility.Sigma

namespace I0_387
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

abbrev arithmeticHalting := OpenTuring.Arithmetic.Machine.Offset.haltsDef offsetMachine

theorem arithmetic_halts_exact :
    ℕ↓[ℒₒᵣ] ⊧ arithmeticHalting.val ↔ blankHalts :=
  (OpenTuring.Arithmetic.Machine.Offset.haltsDef_nat offsetMachine).trans blankHalts_iff_offset.symm

end I0_387

namespace I0_387.Standalone
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic I0451.Standalone
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0_387.Compatibility.Sigma
open OpenTuring.Logic.FirstOrder (compileSigma compileSigma_correct)

def haltingArithmetic : SigmaFormula := published (compileSigma arithmeticHalting.val arithmeticHalting.sigma_prop)

theorem haltingArithmetic_bound : haltingArithmetic.bound 0 :=
  (published_bound _ 0).mpr (compileSigma_correct _ arithmeticHalting.sigma_prop).1

theorem haltingArithmetic_correct (env : Nat → Nat) :
    haltingArithmetic.natEval env ↔ blankHalts := by
  have meaning := (compileSigma_correct _ arithmeticHalting.sigma_prop).2 Nat env
  rw [haltingArithmetic, published_nat]
  refine meaning.symm.trans ?_
  simpa [models_iff, Semiformula.Realize, ← Semiformula.Evalb.eq_1, Matrix.empty_eq]
    using arithmetic_halts_exact

open FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation (arithmeticTranslation pointOfNatObject)

theorem haltingArithmetic_internal {V : Type} [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (values : Nat → V)
    (natural : ∀ i, NatObject (fun x y : V => x ∈ y) (values i)) :
    haltingArithmetic.internalEval (fun x y : V => x ∈ y) values ↔
      arithmeticHalting.val.Evalb (![] : Fin 0 → arithmeticTranslation.Model V) := by
  let env : Nat → arithmeticTranslation.Model V := fun i => pointOfNatObject (natural i)
  have closed : (fun i : Fin 0 => env i.val) = ![] := funext fun i => i.elim0
  rw [haltingArithmetic, published_internal, ← closed]
  exact OpenTuring.OmegaInterpretation.compileSigma_internal_eval _
    arithmeticHalting.sigma_prop env

end I0_387.Standalone
