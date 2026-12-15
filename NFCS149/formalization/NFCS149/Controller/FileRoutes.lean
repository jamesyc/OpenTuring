module
public import NFCS149.Arithmetic
public import NFCS149.Controller.Definitions
public import OpenTuring.RegisterMachine.Tape.UnaryController.FileRoutes

@[expose] public section
namespace NFCS149.Controller
open OpenTuring.Machine.Binary.Terminal

abbrev Route := OpenTuring.RegisterMachine.UnaryController.Route 8 50 machine cells
abbrev checkRouteWith := OpenTuring.RegisterMachine.UnaryController.checkRouteWith (machine := machine) (cells := cells) hardware (by decide : 0 < 50)
abbrev checkRoute := checkRouteWith Segment.check
theorem checkRoute_of_shape : type_of% (OpenTuring.RegisterMachine.UnaryController.checkRoute_of_shape (machine := machine) (cells := cells) hardware (by decide : 0 < 50)) := OpenTuring.RegisterMachine.UnaryController.checkRoute_of_shape (machine := machine) (cells := cells) hardware (by decide : 0 < 50)
theorem checkRoute_knownZero : type_of% (OpenTuring.RegisterMachine.UnaryController.checkRoute_knownZero (machine := machine) (cells := cells) hardware (by decide : 0 < 50)) := OpenTuring.RegisterMachine.UnaryController.checkRoute_knownZero (machine := machine) (cells := cells) hardware (by decide : 0 < 50)
export OpenTuring.RegisterMachine.UnaryController (fileExterior)
abbrev fileEntry := OpenTuring.RegisterMachine.UnaryController.fileEntry (N := 149) (w := 50) cells
abbrev fileIssued := OpenTuring.RegisterMachine.UnaryController.fileIssued (N := 149) cells
theorem cells_nonempty : type_of% (OpenTuring.RegisterMachine.UnaryController.cells_nonempty (by decide : 0 < 50) cells_length) := OpenTuring.RegisterMachine.UnaryController.cells_nonempty (by decide : 0 < 50) cells_length
theorem fileEntry_zero : type_of% (OpenTuring.RegisterMachine.UnaryController.fileEntry_zero (N := 149) (cells := cells) (by decide : 0 < 50)) := OpenTuring.RegisterMachine.UnaryController.fileEntry_zero (N := 149) (cells := cells) (by decide : 0 < 50)
abbrev FileZero := OpenTuring.RegisterMachine.UnaryController.FileZero (R := 8)
theorem file_decrement_zero : type_of% (OpenTuring.RegisterMachine.UnaryController.file_decrement_zero (cells := cells) hardware (by decide : 0 < 50) Arithmetic.handoff cells_length) := OpenTuring.RegisterMachine.UnaryController.file_decrement_zero (cells := cells) hardware (by decide : 0 < 50) Arithmetic.handoff cells_length
abbrev FileRouteResult := OpenTuring.RegisterMachine.UnaryController.FileRouteResult machine cells
theorem file_route_sound : type_of% (OpenTuring.RegisterMachine.UnaryController.file_route_sound hardware (by decide : 0 < 50) Arithmetic.handoff cells_length) := OpenTuring.RegisterMachine.UnaryController.file_route_sound hardware (by decide : 0 < 50) Arithmetic.handoff cells_length

end NFCS149.Controller
