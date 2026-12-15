module

public import OpenTuring.Machine.Binary.Terminal.Packed
public import OpenTuring.Encoding.Bits.Equality

/-! Recover the native tape represented by a packed endpoint. Packing omits
absolute head position and trailing blanks; equality at a common head still
determines the complete native configuration exactly.
-/

@[expose] public section
namespace OpenTuring.Machine.Binary.Terminal
open OpenTuring.Encoding.Bits

theorem packedState_injective {N : Nat} {left right : Option (Fin N)}
    (same : packedState left = packedState right) : left = right := by
  cases left with
  | none =>
    cases right with
    | none => rfl
    | some q => have bound := q.isLt; simp only [packedState] at same; omega
  | some p =>
    cases right with
    | none => have bound := p.isLt; simp only [packedState] at same; omega
    | some q => exact congrArg some (Fin.ext same)

theorem ZConfig.toConfig_eq_of_pack_eq {N : Nat} {left right : ZConfig N}
    (head : left.head = right.head) (same : left.pack = right.pack) :
    left.toConfig = right.toConfig := by
  have states := packedState_injective (congrArg Packed.Configuration.state same)
  have leftBits : bits left.tape.left = bits right.tape.left :=
    congrArg Packed.Configuration.left same
  have rightBits : bits (left.tape.cur :: left.tape.right) =
      bits (right.tape.cur :: right.tape.right) := congrArg Packed.Configuration.right same
  have current : left.tape.cur = right.tape.cur := getD_eq_of_bits_eq rightBits 0
  have tailBits : bits left.tape.right = bits right.tape.right := by
    have h := congrArg (fun n => n / 2) rightBits
    simpa only [bits_div] using h
  refine Config.ext states head ?_
  change left.tape.toTape left.head = right.tape.toTape right.head
  rw [head]
  funext position
  simp only [Zipper.toTape, current]
  split
  · rfl
  · split
    · exact getD_eq_of_bits_eq tailBits _
    · exact getD_eq_of_bits_eq leftBits _

end OpenTuring.Machine.Binary.Terminal
