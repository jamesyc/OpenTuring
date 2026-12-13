module
public import I0_387.SourceControl
public import OpenTuring.RegisterMachine.Observable

/-! The finite register prefix entering the physical initializer's frame.
The executable register bank is interpreted in the arithmetic prefix proof. -/
@[expose] public section
namespace I0_387.SourceBoot
open OpenTuring.RegisterMachine.Observable SourceControl

abbrev State := Nat × List Nat
def read (v : List Nat) : (Store Nat) := fun i => v.getD i 0

def tick (p : Program Nat Nat) (c : State) : Option State := do
  let (pc,v) := c
  match ← p pc with
  | .halt => none
  | .inc r y =>
    if r < v.length then some (y,v.set r (read v r + 1)) else none
  | .dec r z y =>
    if r < v.length then some (if read v r = 0 then (z,v) else (y,v.set r (read v r - 1))) else none

def execute (p : Program Nat Nat) : Nat → State → Option State
  | 0,c => some c
  | n+1,c => (tick p c).bind (execute p n)

def initial : State := (sourceStart, List.replicate 9 0)
def joined : List Nat := [6,0,0,0,2,0,0,1,6]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem join_exact : execute sourceStep 557 initial = some (77,joined) := by decide +kernel

end I0_387.SourceBoot
