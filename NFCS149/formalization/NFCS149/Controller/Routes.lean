module
public import NFCS149.Controller.FileRoutes
public import OpenTuring.RegisterMachine.Tape.UnaryController.Routes

@[expose] public section
namespace NFCS149.Controller
export OpenTuring.RegisterMachine.UnaryController (registerExterior)
abbrev entry := OpenTuring.RegisterMachine.UnaryController.entry (N := 149) (R := 8) (w := 50) cells
abbrev issued := OpenTuring.RegisterMachine.UnaryController.issued (N := 149) (R := 8) cells
theorem increment_issued : type_of% (OpenTuring.RegisterMachine.UnaryController.increment_issued (by decide : 0 < 50) Arithmetic.handoff cells_length) := OpenTuring.RegisterMachine.UnaryController.increment_issued (by decide : 0 < 50) Arithmetic.handoff cells_length
theorem decrement_positive_issued : type_of% (OpenTuring.RegisterMachine.UnaryController.decrement_positive_issued (by decide : 0 < 50) Arithmetic.handoff cells_length) := OpenTuring.RegisterMachine.UnaryController.decrement_positive_issued (by decide : 0 < 50) Arithmetic.handoff cells_length
theorem decrement_zero_issued : type_of% (OpenTuring.RegisterMachine.UnaryController.decrement_zero_issued (by decide : 0 < 50) Arithmetic.handoff cells_length) := OpenTuring.RegisterMachine.UnaryController.decrement_zero_issued (by decide : 0 < 50) Arithmetic.handoff cells_length
abbrev RouteResult := OpenTuring.RegisterMachine.UnaryController.RouteResult (R := 8) machine cells
theorem route_sound : type_of% (OpenTuring.RegisterMachine.UnaryController.route_sound (by decide : 0 < 50) Arithmetic.handoff cells_length) := OpenTuring.RegisterMachine.UnaryController.route_sound (by decide : 0 < 50) Arithmetic.handoff cells_length

end NFCS149.Controller
