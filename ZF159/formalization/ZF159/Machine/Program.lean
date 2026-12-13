module
public import ZF159.Machine.Image
public import OpenTuring.RegisterMachine.Decoder.Tagged
public import OpenTuring.Verification.VerifyInterval

@[expose] public section
namespace ZF159
open OpenTuring.RegisterMachine

def entry (p : PC) : Nat := bank (p.val / 16) >>> (69 * (p.val % 16))

def path (p : PC) : List Bool :=
  (List.range 40).map fun i => (entry p).testBit i

def instruction? (p : PC) : Option (Instruction Reg PC) :=
  let w := entry p
  Tagged.instruction? 8 2283 ((w >>> 40) % 32) ((w >>> 45) % 4096) ((w >>> 57) % 4096)

def validAt (i : Nat) : Bool :=
  if h : i < 2283 then (instruction? ⟨i,h⟩).isSome else false

verify_interval validImage 0 2283 64 using validAt

theorem image_valid (p : PC) : (instruction? p).isSome := by
  simpa only [validAt, p.isLt, ↓reduceDIte, Fin.eta] using validImage p.val (Nat.zero_le _) p.isLt

def program : Program Reg PC := Tagged.program instruction? image_valid

def initial : State Reg PC := ⟨18, fun r => if r.val = 6 then 2 else 0⟩

end ZF159
