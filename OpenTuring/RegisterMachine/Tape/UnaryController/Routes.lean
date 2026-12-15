module
public import OpenTuring.RegisterMachine.Tape.UnaryController.FileRoutes
@[expose] public section
namespace OpenTuring.RegisterMachine.UnaryController

open OpenTuring.Machine.Binary.Terminal
open OpenTuring.RegisterMachine OpenTuring.RegisterMachine.UnaryDecoder

variable {N w R : Nat} {machine : TM N} {cells : Nat → List Bool}
variable {hw : LeftShiftArithHW N R} {success : Fin N} {delay : Nat}
variable (widthPositive : 0 < w)

/-- The tape lying strictly to the left of the cap. -/
def registerExterior (padding : Nat) (registers : Fin R → Nat) : List Bool :=
  fileExterior padding (List.ofFn registers)

/-- A controller entry at a specified cell of its finite window. -/
def entry (cells : Nat → List Bool) (state : Fin N) (head : Fin w) (address : Nat) (base : Int)
    (padding : Nat) (registers : Fin R → Nat) (right : List Bool) : ZConfig N :=
  fileEntry cells state head address base padding (List.ofFn registers) right

/-- An issued instruction at the cap immediately left of the controller. -/
def issued (cells : Nat → List Bool) (state : Fin N) (address : Nat) (base : Int) (padding : Nat)
    (registers : Fin R → Nat) (right : List Bool) : ZConfig N :=
  fileIssued cells state address base padding (List.ofFn registers) right

/-- Arithmetic increment returns to the same controller word with its store
updated and padding extended. -/
theorem increment_issued (h : ControllerHandoff machine hw success delay)
    (cells_length : ∀ addr, (cells addr).length = w) (registers : Fin R → Nat) (register : Fin R)
    (address : Nat) (base : Int) (padding : Nat) (right : List Bool) :
    ∃ k, 0 < k ∧ machine.steps k
      (issued cells (hw.chainI (register.val + 2)) address base padding registers right).toConfig =
      (entry cells success ⟨0, widthPositive⟩ address base (padding + 1)
        (OpenTuring.Store.set registers register (registers register + 1)) right).toConfig := by
  obtain ⟨bit, rest, contents⟩ := cells_nonempty widthPositive cells_length address
  have run := h.increment_store registers register padding bit (rest ++ right) (base - 1)
  unfold entry
  rw [fileEntry_zero widthPositive success address base (padding + 1) _ right bit rest contents]
  have position : base - 1 + 1 = base := by omega
  simpa only [issued, fileIssued, contents, List.cons_append, position] using run

/-- A positive decrement returns to the same controller word with its store
updated and padding extended. -/
theorem decrement_positive_issued (h : ControllerHandoff machine hw success delay)
    (cells_length : ∀ addr, (cells addr).length = w) (registers : Fin R → Nat) (register : Fin R)
    (value : Nat) (positive : registers register = value + 1)
    (address : Nat) (base : Int) (padding : Nat) (right : List Bool) :
    ∃ k, 0 < k ∧ machine.steps k
      (issued cells (hw.chainD (register.val + 2)) address base padding registers right).toConfig =
      (entry cells success ⟨0, widthPositive⟩ address base (padding + 1)
        (OpenTuring.Store.set registers register value) right).toConfig := by
  obtain ⟨bit, rest, contents⟩ := cells_nonempty widthPositive cells_length address
  have run := h.decrement_positive_store registers register value padding positive
    bit (rest ++ right) (base - 1)
  unfold entry
  rw [fileEntry_zero widthPositive success address base (padding + 1) _ right bit rest contents]
  have position : base - 1 + 1 = base := by omega
  simpa only [issued, fileIssued, contents, List.cons_append, position] using run

/-- A zero decrement returns to the same controller word, store and padding. -/
theorem decrement_zero_issued (h : ControllerHandoff machine hw success delay)
    (cells_length : ∀ addr, (cells addr).length = w) (registers : Fin R → Nat) (register : Fin R)
    (zero : registers register = 0) (address : Nat) (base : Int)
    (padding : Nat) (right : List Bool) :
    ∃ k, 0 < k ∧ machine.steps k
      (issued cells (hw.chainD (register.val + 2)) address base padding registers right).toConfig =
      (entry cells hw.readZero ⟨0, widthPositive⟩ address base padding registers right).toConfig := by
  obtain ⟨bit, rest, contents⟩ := cells_nonempty widthPositive cells_length address
  have run := h.decrement_zero_store registers register padding zero
    bit (rest ++ right) (base - 1)
  unfold entry
  rw [fileEntry_zero widthPositive hw.readZero address base padding _ right bit rest contents]
  have position : base - 1 + 1 = base := by omega
  simpa only [issued, fileIssued, contents, List.cons_append, position] using run

/-- The semantic result requested by a finite route. -/
abbrev RouteResult (machine : TM N) (cells : Nat → List Bool) (finish : Option (Fin N × Nat)) (start : Config N)
    (base : Int) (padding : Nat) (registers : Fin R → Nat) (right : List Bool) : Prop :=
  FileRouteResult machine cells finish start base padding (List.ofFn registers) right

/-- Every checked list of controller segments executes correctly with arbitrary
register values, padding and exterior tape, provided its forced-zero register
claims hold. No finite arithmetic bound is part of this theorem. -/
theorem route_sound (h : ControllerHandoff machine hw success delay)
    (cells_length : ∀ addr, (cells addr).length = w) (support : Fin R → Bool) (route : Route R w machine cells)
    (state : Fin N) (head : Fin w) (address : Nat) (finish : Option (Fin N × Nat))
    (checked : checkRoute hw widthPositive support state head address finish route = true)
    (registers : Fin R → Nat) (supported : OpenTuring.RegisterMachine.Supported support registers)
    (base : Int) (padding : Nat) (right : List Bool) :
    RouteResult machine cells finish (entry cells state head address base padding registers right).toConfig
      base padding registers right := by
  apply file_route_sound hw widthPositive h cells_length support route state head address finish checked (List.ofFn registers)
  intro item member r annotation
  have zero := supported r (checkRoute_knownZero hw widthPositive support route state head address finish
    checked item member r annotation)
  refine ⟨regPrefix registers r, regSuffix registers r, regPrefix_length _ _, ?_⟩
  simpa only [zero] using ofFn_split registers r


end OpenTuring.RegisterMachine.UnaryController
