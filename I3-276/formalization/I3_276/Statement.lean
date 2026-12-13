module
public import I3_276.Literal
public import OpenTuring.Logic.History
public import OpenTuring.Theory.I3.ArithmeticSoundness
public import OpenTuring.Machine.Packed
public import OpenTuring.Machine.Simulation

open OpenTuring.Logic.Membership
@[expose] public section

open OpenTuring.Theory.I3

open OpenTuring

namespace I3_276.Shared

namespace Theory

open OpenTuring.Logic.FirstOrder

abbrev ZFAxiom := OpenTuring.Theory.ZF.Axiom
abbrev choiceAxiom := OpenTuring.Logic.Membership.choiceAxiom
abbrev i3Axiom := OpenTuring.Theory.I3.i3Axiom

/-- The axioms of ZF together with Choice and I3. -/
abbrev Axiom := ZFCI3Axiom
abbrev Provable := ZFCI3Provable
abbrev Consistent := ZFCI3Consistent
abbrev Model {V : Type} (E : V → V → Prop) := ZFCI3Model E
abbrev ArithmeticSigma1Sound := OpenTuring.Theory.I3.ArithmeticSigma1Sound.{0}

end Theory

open OpenTuring.Machine.Packed (blank)
open OpenTuring.Logic.FirstOrder

namespace Internal

open OpenTuring.Logic.FirstOrder.Internal
open OpenTuring.SetTheory.Arithmetic

variable {V : Type} (E : V → V → Prop)

def LiteralStep (s t : Configuration V) : Prop :=
  ∃ q : Fin 276, Numeral E q.val s.state ∧ ∃ read : Bool,
    let row := literal[2 * q.val + (if read then 1 else 0)]?.getD 0
    Move E read (row / 2 % 2 == 1) (row % 2 == 1) (row / 4) s t

/-- An internal finite history of the exact 276-state machine. Its length
and entries may be nonstandard in a model of ZFC + I3. -/
def Halts : Prop :=
  ∃ n domain history zero start finish,
    NatObject E n ∧ Succ E n domain ∧ FunctionOn E history domain ∧ Empty E zero ∧
      ConfigurationCode E ⟨zero, zero, zero⟩ start ∧ At E history zero start ∧
      At E history n finish ∧
      (∃ final, ConfigurationCode E final finish ∧ Numeral E 276 final.state) ∧
      ∀ i, E i n → ∃ next s t before after, Succ E i next ∧
        At E history i before ∧ At E history next after ∧
        ConfigurationCode E s before ∧ ConfigurationCode E t after ∧ LiteralStep E s t

end Internal

/-- A closed set-theoretic sentence for halting of the 276-state machine. -/
def RepresentsHalting (H : Formula) : Prop :=
  Closed H ∧ ∀ (V : Type) (E : V → V → Prop), Nonempty V → Theory.Model E →
    ∀ env : Nat → V, eval E H env ↔ Internal.Halts E

/-- Conditional independence for the literal 276-state machine on a blank tape. -/
def ExactClaim : Prop :=
  ∃ H : Formula, RepresentsHalting H ∧
    (Theory.Consistent → ¬ OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step machine) blank ∧ ¬ Theory.Provable (Neg H)) ∧
    (Theory.ArithmeticSigma1Sound → ¬ Theory.Provable H ∧ ¬ Theory.Provable (Neg H))

/-- The conditional independence proposition for the literal I3-276 machine. -/
abbrev IndependenceChallenge : Prop := ExactClaim

end I3_276.Shared
