module

public import OpenTuring.Machine.Binary
public import OpenTuring.Encoding.Bits

/-! Natural number encodings of binary tape halves. -/

@[expose] public section
namespace OpenTuring.Machine.Binary.TapeEncoding

open OpenTuring.Encoding.Bits

/-- The closest cell is the least significant bit. Trailing blanks contribute zero. -/
def packHalf (half : _root_.Turing.ListBlank Bool) : Nat :=
  half.liftOn OpenTuring.Encoding.Bits.bits (by
    rintro bits _ ⟨n, rfl⟩
    exact (bits_append_zeros bits n).symm)

@[simp] theorem packHalf_cons (bit : Bool) (half : _root_.Turing.ListBlank Bool) :
    packHalf (half.cons bit) = 2 * packHalf half + bit.toNat := by
  cases bit <;> induction half using _root_.Turing.ListBlank.induction_on <;> rfl

@[simp] theorem packHalf_head (half : _root_.Turing.ListBlank Bool) :
    packHalf half % 2 = half.head.toNat := by
  conv_lhs => rw [← _root_.Turing.ListBlank.cons_head_tail half, packHalf_cons]
  cases half.head <;> simp

@[simp] theorem packHalf_tail (half : _root_.Turing.ListBlank Bool) :
    packHalf half / 2 = packHalf half.tail := by
  conv_lhs => rw [← _root_.Turing.ListBlank.cons_head_tail half, packHalf_cons]
  cases half.head
  · simp
  · simp; omega

@[simp] theorem packHalf_mk (bits : List Bool) :
    packHalf (_root_.Turing.ListBlank.mk bits) = OpenTuring.Encoding.Bits.bits bits := rfl

end OpenTuring.Machine.Binary.TapeEncoding
