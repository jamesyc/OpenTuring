module
public import OpenTuring.Logic.BinaryHistoryFormula.Scoped

open OpenTuring.Logic.Membership

/-! A table lookup that emits the source numeral once per state, outside its two
read branches. This is an alternative encoding of the same membership relation. -/
@[expose] public section
namespace OpenTuring.Logic.Membership.UncheckedSetFormula

open OpenTuring.Machine.Binary
variable {Q : Type v}

/-- Grouping only changes the placement of the source test. Parameterize
both tests so that the two numeral encodings share the same row order. -/
def groupedBinaryStepWith (test : Nat → Nat → UncheckedSetFormula)
    (action : Bool → Bool → Bool → Nat → Levels → Levels → UncheckedSetFormula)
    (states : List Q) (code : Q → Nat) (table : Transition Q) (s t : Levels) : UncheckedSetFormula :=
  anyOf (states.map fun q => both (test (code q) s.state)
    (anyOf ([false, true].map fun read =>
      match table q read with
      | none => falsity
      | some a => action read a.write (match a.direction with | .right => true | .left => false)
          (code a.next) s t)))

variable (states : List Q) (code : Q → Nat) (table : Transition Q)

/-- Historical unary grouped rows. -/
def groupedBinaryStep (s t : Levels) : UncheckedSetFormula :=
  groupedBinaryStepWith numeral move states code table s t

/-- Compact tests for both the single source and each live destination. -/
def groupedBinaryStepCompact (s t : Levels) : UncheckedSetFormula :=
  groupedBinaryStepWith compactNumeral moveCompact states code table s t

private theorem scope_groupedBinaryStepWith
    {test : Nat → Nat → UncheckedSetFormula}
    {action : Bool → Bool → Bool → Nat → Levels → Levels → UncheckedSetFormula}
    {s t : Levels} {d : Nat}
    (source : ∀ n, Scoped d (test n s.state))
    (target : ∀ r w b n, Scoped d (action r w b n s t)) :
    Scoped d (groupedBinaryStepWith test action states code table s t) := by
  simp only [groupedBinaryStepWith, scope_anyOf, List.forall_mem_map, scope_both]
  intro q _
  refine ⟨source _, ?_⟩
  intro read _
  cases table q read with
  | none => exact scope_falsity _
  | some a => exact target _ _ _ _

theorem scope_groupedBinaryStep {s t : Levels} {d : Nat} (hs : inScope d s) (ht : inScope d t) :
    Scoped d (groupedBinaryStep states code table s t) :=
  scope_groupedBinaryStepWith states code table (test := numeral) (action := move)
    (fun _ => scope_numeral _ hs.1) (fun _ _ _ _ => scope_move _ _ _ _ hs ht)

theorem scope_groupedBinaryStepCompact {s t : Levels} {d : Nat} (hs : inScope d s) (ht : inScope d t) :
    Scoped d (groupedBinaryStepCompact states code table s t) :=
  scope_groupedBinaryStepWith states code table (test := compactNumeral) (action := moveCompact)
    (fun _ => scope_compactNumeral _ hs.1) (fun _ _ _ _ => scope_moveCompact _ _ _ _ hs ht)

end OpenTuring.Logic.Membership.UncheckedSetFormula

namespace OpenTuring.Logic.Membership.HistoryEdge
open OpenTuring.Machine.Binary UncheckedSetFormula

def groupedUnary {Q : Type v} (labels : StateEncoding Q) (table : Transition Q) : HistoryEdge :=
  fun s t => ⟨groupedBinaryStep labels.states labels.code table s.raw t.raw _,
    scope_groupedBinaryStep _ _ _ s.scope t.scope⟩

/-- The checked grouped edge uses compact labels without renumbering states. -/
def grouped {Q : Type v} (labels : StateEncoding Q) (table : Transition Q) : HistoryEdge :=
  fun s t => ⟨groupedBinaryStepCompact labels.states labels.code table s.raw t.raw _,
    scope_groupedBinaryStepCompact _ _ _ s.scope t.scope⟩

end OpenTuring.Logic.Membership.HistoryEdge
