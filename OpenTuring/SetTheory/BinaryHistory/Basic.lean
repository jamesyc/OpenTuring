module
public import OpenTuring.Logic.History
public import OpenTuring.Machine.Binary.Transition
public import OpenTuring.SetTheory.Arithmetic.Internal


/-! A binary run is recorded by three function graphs in the membership
structure. They share the model's successor of the final time as their domain,
so the initial square, tape stacks, and number of steps are all internal. -/

@[expose] public section
namespace OpenTuring.SetTheory.Arithmetic
open OpenTuring.Logic.FirstOrder
open OpenTuring.Machine.Binary (Transition)

variable {V : Type u} (E : V → V → Prop)

def TapeMove (read write : Bool) (direction : OpenTuring.Machine.Binary.Direction) (l r l' r' : V) : Prop :=
  ∃ t, BitCons E read t r ∧
    match direction with
    | .right => BitCons E write l l' ∧ r' = t
    | .left => ∃ bit : Bool, ∃ middle,
        BitCons E bit l' l ∧ BitCons E write t middle ∧ BitCons E bit middle r'

def BinaryStep {Q : Type v} (code : Q → Nat) (table : Transition Q)
    (s t : Internal.Configuration V) : Prop :=
  ∃ q : Q, ∃ b : Bool, ∃ action, table q b = some action ∧ Numeral E (code q) s.state ∧
    Internal.Move E b action.write
      (match action.direction with | .right => true | .left => false) (code action.next) s t

def EdgeAt (step : Internal.Configuration V → Internal.Configuration V → Prop)
    (qs ls rs i j : V) : Prop :=
  ∃ q l r q' l' r', At E qs i q ∧ At E ls i l ∧ At E rs i r ∧
    At E qs j q' ∧ At E ls j l' ∧ At E rs j r' ∧ step ⟨q, l, r⟩ ⟨q', l', r'⟩

/-- The graphs record an initial configuration, a sequence of successful
transitions, and a terminal configuration. The initial predicate can also
refer to the model object chosen as time zero. -/
def HaltingHistory (step : Internal.Configuration V → Internal.Configuration V → Prop)
    (initial : V → Internal.Configuration V → Prop)
    (terminal : Internal.Configuration V → Prop) : Prop :=
  ∃ k dom z qs ls rs, NatObject E k ∧ Succ E k dom ∧ Empty E z ∧
    FunctionOn E qs dom ∧ FunctionOn E ls dom ∧ FunctionOn E rs dom ∧
    (∃ q l r, At E qs z q ∧ At E ls z l ∧ At E rs z r ∧ initial z ⟨q, l, r⟩) ∧
    (∀ i, E i k → ∃ j, Succ E i j ∧ EdgeAt E step qs ls rs i j) ∧
    ∃ q l r, At E qs k q ∧ At E ls k l ∧ At E rs k r ∧ terminal ⟨q, l, r⟩

def BlankStart (start : Nat) (zero : V) (c : OpenTuring.Logic.FirstOrder.Internal.Configuration V) : Prop :=
  (if start = 0 then c.state = zero else Numeral E start c.state) ∧
    c.left = zero ∧ c.right = zero

/-- The current state and scanned bit select an undefined entry. -/
def MissingBinaryRow {Q : Type v} (code : Q → Nat) (table : Transition Q)
    (c : OpenTuring.Logic.FirstOrder.Internal.Configuration V) : Prop :=
  ∃ q b tail, table q b = none ∧ Numeral E (code q) c.state ∧ BitCons E b tail c.right

end OpenTuring.SetTheory.Arithmetic
