module
public import I3_276.Machine.Decoder
public import I3_276.Machine.DecodeEdge
@[expose] public section

open I3_276.Shared
namespace I3_276.VM.Decoder

open Header

theorem pack_digits (w n : Nat) (tail : List Bool) (bound : w < 2^n) :
    packBits ((digits w n).map (· == '1') ++ tail) = w + 2^n * packBits tail := by
  induction n generalizing w with
  | zero =>
    have : w = 0 := by simpa using bound
    simp [digits,this]
  | succ n ih =>
    have hb : w / 2 < 2^n := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by simpa [Nat.pow_succ] using bound)
    simp only [digits, List.map_cons, List.cons_append, packBits, push, ih _ hb, Nat.pow_succ]
    rcases Nat.mod_two_eq_zero_or_one w with e|e <;> simp [e,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm] <;> omega

theorem pack_marks (n : Nat) : packBits (List.replicate n true) = 2^(n+1)-1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,packBits,push,ih,show 2^(n+1+1) = 2^(n+1)*2 by rw [Nat.pow_succ]]
    have pos : 0 < 2^(n+1) := Nat.pow_pos (by decide)
    simp only [Bool.toNat_true]; omega

/-- The literal window is packed directly from its stored bits. Padding with
ones up to width 64 includes a high sentinel for bounded-window traversal. -/
def slotEntry (i : Nat) : Header.State :=
  let parts := addressParts i
  let n := parts.1
  ⟨78,true,Header.packBits [true,false,true,true,true,true,true,false,false],
    parts.2 + 2^n * (2^(64-n+1)-1)⟩

theorem slotEntry_eq (i : Nat) : slotEntry i = Header.entry (addrDigits i) := by
  have bound : word i < 2^(width i) := Nat.mod_lt _ (Nat.pow_pos (by decide))
  change (⟨78, true, _, word i + 2^(width i) * (2^(64-width i+1)-1)⟩ : Header.State) =
    Header.entry (digits (word i) (width i))
  simp [Header.entry,OpenTuring.RegisterMachine.DecoderFrame.PackedDecoder.entry,
    RegisterCore.decoder,layout,controlBits,digits_length,pack_digits _ _ _ bound,pack_marks]

def siteCheck (i : Nat) : Bool :=
  let inbound := fastSeek boundary 200 (slotEntry i)
  match cmd i with
  | .inc r dst => r < 11 && regAt .inc r inbound (slotEntry dst)
  | .decNZ r z nz => r < 11 && regAt .zero r inbound (slotEntry z) && regAt .pos r inbound (slotEntry nz)
  | .jmp dst => jumpAt (slotEntry i) (slotEntry dst)
  | .halt => checkStop (frameNames (addrDigits i) 64 variables)

end I3_276.VM.Decoder
