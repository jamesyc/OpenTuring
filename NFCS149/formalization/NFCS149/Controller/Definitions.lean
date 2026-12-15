module

public import NFCS149.Table
public import OpenTuring.RegisterMachine.Tape.UnaryController.Window

/-! A finite controller segment and its arbitrary-exterior tape semantics.
The extra known cell on the left is the unary cap. A successful replay stops
there without reading it; the shared window theorem then supplies the actual
tape run for every exterior register file and right-hand tape suffix.
-/

@[expose] public section
namespace NFCS149.Controller
open OpenTuring.Machine.Binary.Terminal
open OpenTuring.Machine.Binary.Terminal.Window

def cells (address : Nat) : List Bool :=
  (List.range 40).map (fun i => !(address.testBit (39 - i))) ++
    [true, false, false, false, true, false, true, false, true, true]

theorem cells_length (address : Nat) : (cells address).length = 50 := by simp [cells]

abbrev Segment := OpenTuring.RegisterMachine.UnaryController.Segment (w := 50) machine cells

namespace Segment
abbrev check (s : Segment) := OpenTuring.RegisterMachine.UnaryController.Segment.check s
abbrev reaches (s : Segment) := OpenTuring.RegisterMachine.UnaryController.Segment.reaches s cells_length
abbrev halts (s : Segment) := OpenTuring.RegisterMachine.UnaryController.Segment.halts s cells_length
end Segment

end NFCS149.Controller
