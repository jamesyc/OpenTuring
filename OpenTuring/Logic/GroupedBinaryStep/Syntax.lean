module
public import OpenTuring.Logic.BinaryHistoryFormula.Scoped

open OpenTuring.Logic.Membership

/-! A table lookup that emits the source numeral once per state, outside its two
read branches. This is an alternative encoding of the same membership relation. -/
@[expose] public section
namespace OpenTuring.Logic.Membership.UncheckedSetFormula

open OpenTuring.Machine.Binary
variable {Q : Type v}

def groupedBinaryStep (states : List Q) (code : Q → Nat) (table : Transition Q)
    (s t : Levels) : UncheckedSetFormula :=
  anyOf (states.map fun q => both (numeral (code q) s.state)
    (anyOf ([false, true].map fun read =>
      match table q read with
      | none => falsity
      | some a => move read a.write (match a.direction with | .right => true | .left => false) (code a.next) s t)))

theorem scope_groupedBinaryStep (states : List Q) (code : Q → Nat) (table : Transition Q)
    {s t : Levels} {d : Nat} (hs : inScope d s) (ht : inScope d t) :
    Scoped d (groupedBinaryStep states code table s t) := by
  simp only [groupedBinaryStep, scope_anyOf, List.forall_mem_map, scope_both]
  intro q _
  refine ⟨scope_numeral _ hs.1, ?_⟩
  intro read _
  cases table q read with
  | none => exact scope_falsity _
  | some a => exact scope_move _ _ _ _ hs ht

end OpenTuring.Logic.Membership.UncheckedSetFormula

namespace OpenTuring.Logic.Membership.HistoryEdge
open OpenTuring.Machine.Binary UncheckedSetFormula

def grouped {Q : Type v} (labels : StateEncoding Q) (table : Transition Q) : HistoryEdge :=
  fun s t => ⟨groupedBinaryStep labels.states labels.code table s.raw t.raw _,
    scope_groupedBinaryStep _ _ _ s.scope t.scope⟩

end OpenTuring.Logic.Membership.HistoryEdge
