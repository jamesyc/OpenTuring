module
import OpenTuring.RegisterMachine.Tape.UnarySimulation

open OpenTuring.RegisterMachine.DecoderFrame

example (layout : UnaryLayout) (pc : List Bool) (width r : Nat) (hr : r < layout.count)
    (values : Nat → Nat) (slack : Nat) (zero : values r = 0) :
    FrameReading.native.read
      (layout.frameAtLeast pc width (OpenTuring.Store.set «variables» r [])) (layout.values values slack) =
    FrameReading.native.read (layout.frameAtLeast pc width «variables») (layout.values values slack) :=
  FrameReading.native.empty layout pc width r hr values slack zero
