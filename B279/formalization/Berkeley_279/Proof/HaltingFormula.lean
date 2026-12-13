module
public import Berkeley_279.Statement
public import OpenTuring.SetTheory.PackedHalting

open OpenTuring.Logic.Membership
@[expose] public section

namespace Berkeley_279
open OpenTuring.Logic.FirstOrder
open OpenTuring.Logic.Membership.UncheckedSetFormula
open OpenTuring.Machine.Packed
open OpenTuring.SetTheory.Arithmetic

/-- An internally finite blank-tape history of the literal table. Its domain
may use nonstandard natural-number objects when the structure is nonstandard.
All state labels and transition rows come from the supplied packed machine. -/
def InternalHalts {V : Type} (mem : V → V → Prop) : Prop :=
  HaltingHistory mem
    (BinaryStep mem (stateEncoding Machine.machine 0).code (symbolicTable Machine.machine 0))
    (BlankStart mem ((stateEncoding Machine.machine 0).code (startLabel Machine.machine 0)))
    (MissingBinaryRow mem (stateEncoding Machine.machine 0).code (symbolicTable Machine.machine 0))

/-- Exact semantic meaning, in any membership structure, of the selected
sentence. This does not use a standard-natural-number assumption. -/
theorem haltingSentence_represents {V : Type} (mem : V → V → Prop) (env : Nat → V) :
    eval mem haltingSentence env ↔ InternalHalts mem :=
  eval_binaryHalting (stateEncoding Machine.machine 0)
    (symbolicTable Machine.machine 0) (startLabel Machine.machine 0) mem env

/-- In the standard set universe, the same sentence agrees with actual finite
execution of the supplied table from blank tape. -/
theorem standard_halting_iff (env : Nat → ZFSet.{0}) :
    eval OpenTuring.SetTheory.Standard.memSet haltingSentence env ↔
      OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step Machine.machine) blank :=
  OpenTuring.SetTheory.Standard.eval_packedHalting_iff_halts Machine.machine 0 env

end Berkeley_279
