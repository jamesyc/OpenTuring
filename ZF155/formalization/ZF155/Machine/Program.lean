module
public import ZF155.Machine.Image
public import OpenTuring.RegisterMachine.Decoder.Tagged
public import OpenTuring.Verification.VerifyInterval

@[expose] public section
namespace ZF155
open OpenTuring.RegisterMachine

def entry (p : PC) : Nat := bank (p.val / 16) >>> (65 * (p.val % 16))

def path (p : PC) : List Bool :=
  (List.range 36).map fun i => (entry p).testBit i

def instruction? (p : PC) : Option (Instruction Reg PC) :=
  let w := entry p
  Tagged.instruction? 8 2313 ((w >>> 36) % 32) ((w >>> 41) % 4096) ((w >>> 53) % 4096)

def validAt (i : Nat) : Bool :=
  if h : i < 2313 then (instruction? ⟨i,h⟩).isSome else false

verify_interval validImage 0 2313 64 using validAt

theorem image_valid (p : PC) : (instruction? p).isSome := by
  simpa only [validAt, p.isLt, ↓reduceDIte, Fin.eta] using validImage p.val (Nat.zero_le _) p.isLt

def program : Program Reg PC := Tagged.program instruction? image_valid

def initial : State Reg PC := ⟨20, fun r => if r.val = 6 then 2 else 0⟩

end ZF155
