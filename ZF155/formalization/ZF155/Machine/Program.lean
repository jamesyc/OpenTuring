module
public import ZF155.Machine.Image
public import OpenTuring.RegisterMachine.Decoder.Tagged
public import OpenTuring.Verification.VerifyInterval

@[expose] public section
namespace ZF155
open OpenTuring.RegisterMachine

def layout : Tagged.Layout := ⟨36, 5, 12⟩

def entry (p : PC) : Nat := layout.entry bank 16 p.val

def path (p : PC) : List Bool := layout.path (entry p)

def instruction? (p : PC) : Option (Instruction Reg PC) :=
  layout.decode 8 2313 (entry p)

def validAt (i : Nat) : Bool :=
  if h : i < 2313 then (instruction? ⟨i,h⟩).isSome else false

verify_interval validImage 0 2313 64 using validAt

theorem image_valid (p : PC) : (instruction? p).isSome := by
  simpa only [validAt, p.isLt, ↓reduceDIte, Fin.eta] using validImage p.val (Nat.zero_le _) p.isLt

def program : Program Reg PC := Tagged.program instruction? image_valid

def initial : State Reg PC := ⟨20, fun r => if r.val = 6 then 2 else 0⟩

end ZF155
