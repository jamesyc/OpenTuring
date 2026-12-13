module
public import I0_387.Source.AXSites
public import I0_387.Source.AxiomOrder
public import OpenTuring.Verification.VerifyInterval
public import I0_387.Source.MacroReturn
import all Init.Data.Array.Basic
import all Init.Data.Array.Set
import all Init.Data.Nat.Control
import all Init.Data.Char.Basic
import all Init.Prelude

@[expose] public section

/-! Finite source-level return checks. A template exit is matched by the
next observable source instruction, allowing the decoder's pure returns.
Only operator control flow is checked; register values remain abstract. -/
namespace I0_387Native.Program.AXCheck
open I0_387 OpenTuring.RegisterMachine.Observable I0_387.Source.AXSites

def check (i : Nat) : Bool :=
  if i ≥ 261 then true else
    match Source.AX.ax392[i]? with
    | none => false
    | some c => sourceLetterCheck c (site i) (site (i+1))

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option Elab.async false

verify_interval allSites 0 261 8 using check

theorem checked (i : Nat) (bound : i < 261) : check i = true :=
  allSites i (Nat.zero_le _) bound

end I0_387Native.Program.AXCheck
