module
public import OpenTuring.RegisterMachine.Tape.UnaryController.Window
public import OpenTuring.RegisterMachine.Tape.ControllerHandoff
public import OpenTuring.Machine.Binary.Terminal.Simulation
public import OpenTuring.RegisterMachine.Support
@[expose] public section
namespace OpenTuring.RegisterMachine.UnaryController

open OpenTuring.Machine.Binary.Terminal
open OpenTuring.RegisterMachine.UnaryFrame OpenTuring.RegisterMachine.UnaryDecoder

variable {N w R : Nat} {machine : TM N} {cells : Nat → List Bool}

/-- Finite controller replay with an optional physically present, known-zero
register test between consecutive segments. -/

abbrev Route (R w : Nat) (machine : TM N) (cells : Nat → List Bool) :=
  List (Segment (w := w) machine cells × Option (Fin R))

variable (hw : LeftShiftArithHW N R) (widthPositive : 0 < w)

-- A wire shape need not expose the transition proof.
abbrev zeroSelector (r : Fin R) := hw.chainD (r.val + 2)

/-- Validate a route from a controller position to an issued selector or halt.
`finish = none` requests a physical halt. An absent intermediate annotation
marks the final segment; an annotation names an inserted zero decrement. -/
def checkRouteWith (hw : LeftShiftArithHW N R) (widthPositive : 0 < w) (segmentCheck : Segment (w := w) machine cells → Bool) (support : Fin R → Bool) (state : Fin N) (head : Fin w)
    (address : Nat) (finish : Option (Fin N × Nat)) : Route R w machine cells → Bool
  | [] => false
  | (segment, extra) :: rest =>
      segmentCheck segment && (segment.state == state) && (segment.head == head) &&
        (segment.address == address) &&
        match extra with
        | some register =>
            (segment.target == (zeroSelector hw register).val) && !support register &&
              checkRouteWith hw widthPositive segmentCheck support hw.readZero ⟨0, widthPositive⟩ segment.result finish rest
        | none =>
            rest.isEmpty && match finish with
            | some (target, result) => (segment.target == target.val) && (segment.result == result)
            | none => segment.target == N
termination_by structural route => route

/-- Full route validation, including every finite segment replay. -/
abbrev checkRoute := checkRouteWith (machine := machine) (cells := cells) hw widthPositive Segment.check

/-- Finite route linking can reuse independent proofs of segment replay. -/
theorem checkRoute_of_shape (support : Fin R → Bool) (route : Route R w machine cells)
    (state : Fin N) (head : Fin w) (address : Nat) (finish : Option (Fin N × Nat))
    (shape : checkRouteWith hw widthPositive (fun _ => true) support state head address finish route = true)
    (segmentsChecked : ∀ item ∈ route, item.1.check = true) :
    checkRoute hw widthPositive support state head address finish route = true := by
  have same : checkRoute hw widthPositive support state head address finish route =
      checkRouteWith hw widthPositive (fun _ => true) support state head address finish route := by
    clear shape
    induction route generalizing state head address with
    | nil => rfl
    | cons item rest ih =>
        rcases item with ⟨segment, extra⟩
        have current := segmentsChecked (segment, extra) (by simp)
        have remaining : ∀ item ∈ rest, item.1.check = true := by
          intro item member
          exact segmentsChecked item (List.mem_cons_of_mem _ member)
        simp only [checkRoute, checkRouteWith, current]
        cases extra with
        | none => rfl
        | some register =>
            simp only [show checkRouteWith hw widthPositive Segment.check support hw.readZero ⟨0, widthPositive⟩ segment.result finish rest =
              checkRouteWith hw widthPositive (fun _ => true) support hw.readZero ⟨0, widthPositive⟩ segment.result finish rest from
                ih hw.readZero ⟨0, widthPositive⟩ segment.result remaining]
  exact same.trans shape

/-- Extract exactly the zero facts asserted by a checked route. -/
theorem checkRoute_knownZero (support : Fin R → Bool) (route : Route R w machine cells)
    (state : Fin N) (head : Fin w) (address : Nat) (finish : Option (Fin N × Nat))
    (checked : checkRoute hw widthPositive support state head address finish route = true) :
    ∀ item ∈ route, ∀ r, item.2 = some r → support r = false := by
  induction route generalizing state head address with
  | nil => simp
  | cons item rest ih =>
      rcases item with ⟨segment, extra⟩
      simp only [checkRoute, checkRouteWith, Bool.and_eq_true, beq_iff_eq] at checked
      have tailCheck := checked.2
      cases extra with
      | none =>
          cases rest with
          | nil =>
              intro item member r annotation
              have same : item = (segment, none) := by simpa only [List.mem_cons, List.not_mem_nil, or_false] using member
              subst item
              cases annotation
          | cons item tail => simp at tailCheck
      | some selected =>
          simp only [Bool.and_eq_true, beq_iff_eq] at tailCheck
          have zero : support selected = false := by
            cases value : support selected <;> simp_all
          intro item member r annotation
          rcases List.mem_cons.mp member with same | member
          · subst item
            have same : selected = r := Option.some.inj annotation
            exact same ▸ zero
          · exact ih hw.readZero ⟨0, widthPositive⟩ segment.result tailCheck.2 item member r annotation

/-- The tape lying strictly to the left of the cap. -/
def fileExterior (padding : Nat) (registers : List Nat) : List Bool :=
  List.replicate padding true ++ [false, false] ++ registerBits registers []

/-- A controller entry at a specified cell of its finite window. -/
def fileEntry (cells : Nat → List Bool) (state : Fin N) (head : Fin w) (address : Nat) (base : Int)
    (padding : Nat) (registers : List Nat) (right : List Bool) : ZConfig N :=
  ⟨some state, base + head.val,
    ⟨((true :: cells address).take (head.val + 1)).reverse ++ fileExterior padding registers,
      ((true :: cells address).drop (head.val + 1)).headD false,
      ((true :: cells address).drop (head.val + 1)).tail ++ right⟩⟩

/-- An issued instruction at the cap immediately left of the controller. -/
def fileIssued (cells : Nat → List Bool) (state : Fin N) (address : Nat) (base : Int) (padding : Nat)
    (registers : List Nat) (right : List Bool) : ZConfig N :=
  NativeHandoff.capFrame state (base - 1) padding registers (cells address ++ right)

theorem cells_nonempty (widthPositive : 0 < w)
    (cells_length : ∀ addr, (cells addr).length = w) (address : Nat) : ∃ bit rest, cells address = bit :: rest := by
  cases eq : cells address with
  | nil => have length := cells_length address; simp [eq] at length; omega
  | cons bit rest => exact ⟨bit, rest, rfl⟩

theorem fileEntry_zero (widthPositive : 0 < w) (state : Fin N) (address : Nat) (base : Int)
    (padding : Nat) (registers : List Nat) (right : List Bool)
    (bit : Bool) (rest : List Bool) (contents : cells address = bit :: rest) :
    fileEntry cells state ⟨0, widthPositive⟩ address base padding registers right =
      ControllerHandoff.controllerFrame state base padding registers bit (rest ++ right) := by
  simp [fileEntry, contents, fileExterior, ControllerHandoff.controllerFrame,
    List.replicate_succ, List.append_assoc]

/-- A selected zero register is physically present in this finite file. -/
def FileZero (registers : List Nat) (register : Fin R) : Prop :=
  ∃ before after, before.length = register.val ∧ registers = before ++ 0 :: after

variable {resume : Fin N} {delay : Nat}

theorem file_decrement_zero (h : ControllerHandoff machine hw resume delay)
    (cells_length : ∀ addr, (cells addr).length = w)
    (registers : List Nat) (register : Fin R)
    (zero : FileZero registers register) (address : Nat) (base : Int)
    (padding : Nat) (right : List Bool) :
    ∃ k, 0 < k ∧ machine.steps k
      (fileIssued cells (zeroSelector hw register) address base padding registers right).toConfig =
      (fileEntry cells hw.readZero ⟨0, widthPositive⟩ address base padding registers right).toConfig := by
  obtain ⟨before, after, length, rfl⟩ := zero
  obtain ⟨bit, rest, contents⟩ := cells_nonempty widthPositive cells_length address
  have run := h.decrement_zero before after padding bit (rest ++ right) (base - 1)
    (by rw [length]; have bound := register.isLt; omega)
  rw [fileEntry_zero widthPositive hw.readZero address base padding _ right bit rest contents]
  have position : base - 1 + 1 = base := by omega
  simpa only [fileIssued, contents, List.cons_append, position, length, zeroSelector] using run

/-- The semantic result requested by a finite route. -/
def FileRouteResult (machine : TM N) (cells : Nat → List Bool) (finish : Option (Fin N × Nat)) (start : Config N)
    (base : Int) (padding : Nat) (registers : List Nat) (right : List Bool) : Prop :=
  match finish with
  | some (state, address) => ∃ k, 0 < k ∧ machine.steps k start =
      (fileIssued cells state address base padding registers right).toConfig
  | none => machine.HaltsFrom start

private theorem prepend_file_result {finish : Option (Fin N × Nat)} {start middle : Config N}
    {base : Int} {padding : Nat} {registers : List Nat} {right : List Bool}
    (initialRun : machine.Reaches start middle)
    (suffix : FileRouteResult machine cells finish middle base padding registers right) :
    FileRouteResult machine cells finish start base padding registers right := by
  cases finish with
  | none => exact (TM.haltsFrom_iff_of_reaches initialRun).mpr suffix
  | some finish =>
      obtain ⟨first, firstRun⟩ := initialRun
      obtain ⟨last, positive, lastRun⟩ := suffix
      refine ⟨first + last, by omega, ?_⟩
      rw [TM.steps_add, firstRun, lastRun]

/-- Every checked list of controller segments executes correctly with arbitrary
register values, padding and exterior tape, provided its forced-zero register
claims hold. No finite arithmetic bound is part of this theorem. -/
theorem file_route_sound (h : ControllerHandoff machine hw resume delay)
    (cells_length : ∀ addr, (cells addr).length = w) (support : Fin R → Bool) (route : Route R w machine cells)
    (state : Fin N) (head : Fin w) (address : Nat) (finish : Option (Fin N × Nat))
    (checked : checkRoute hw widthPositive support state head address finish route = true)
    (registers : List Nat)
    (present : ∀ item ∈ route, ∀ register, item.2 = some register → FileZero registers register)
    (base : Int) (padding : Nat) (right : List Bool) :
    FileRouteResult machine cells finish (fileEntry cells state head address base padding registers right).toConfig
      base padding registers right := by
  induction route generalizing state head address with
  | nil => simp [checkRoute, checkRouteWith] at checked
  | cons item rest ih =>
      rcases item with ⟨segment, extra⟩
      simp only [checkRoute, checkRouteWith, Bool.and_eq_true, beq_iff_eq] at checked
      obtain ⟨⟨⟨⟨segmentCheck, stateEq⟩, headEq⟩, addressEq⟩, tailCheck⟩ := checked
      subst state
      subst head
      subst address
      cases extra with
      | none =>
          cases finish with
          | none =>
              simp only [Bool.and_eq_true, beq_iff_eq] at tailCheck
              have terminal : segment.target = N := tailCheck.2
              obtain ⟨steps, halted⟩ := segment.halts cells_length segmentCheck terminal base
                (fileExterior padding registers) right
              refine ⟨steps, ?_⟩
              change (machine.steps steps (segment.start base
                (fileExterior padding registers) right).toConfig).IsHalted
              rw [← TM.zsteps_toConfig, ZConfig.isHalted_toConfig]
              exact halted
          | some finish =>
              rcases finish with ⟨target, result⟩
              simp only [Bool.and_eq_true, beq_iff_eq] at tailCheck
              have targetEq : segment.target = target.val := tailCheck.2.1
              have resultEq : segment.result = result := tailCheck.2.2
              have bound : segment.target < N := targetEq ▸ target.isLt
              obtain ⟨steps, positive, run⟩ := segment.reaches cells_length segmentCheck bound base
                (fileExterior padding registers) right
              refine ⟨steps, positive, ?_⟩
              change machine.steps steps (segment.start base
                (fileExterior padding registers) right).toConfig = _
              rw [← TM.zsteps_toConfig, run]
              apply congrArg ZConfig.toConfig
              simp only [Segment.finish, fileIssued, NativeHandoff.capFrame, fileExterior, resultEq]
              exact ZConfig.ext (congrArg some (Fin.ext targetEq)) rfl rfl
      | some register =>
          simp only [Bool.and_eq_true, beq_iff_eq] at tailCheck
          have targetEq : segment.target = (zeroSelector hw register).val := tailCheck.1.1
          have zero : FileZero registers register :=
            present (segment, some register) List.mem_cons_self register rfl
          have bound : segment.target < N := targetEq ▸ (zeroSelector hw register).isLt
          obtain ⟨steps, positive, run⟩ := segment.reaches cells_length segmentCheck bound base
            (fileExterior padding registers) right
          have endEq : segment.finish bound base (fileExterior padding registers) right =
              fileIssued cells (zeroSelector hw register) segment.result base padding registers right := by
            simp only [Segment.finish, fileIssued, NativeHandoff.capFrame, fileExterior]
            exact ZConfig.ext (congrArg some (Fin.ext targetEq)) rfl rfl
          rw [endEq] at run
          obtain ⟨zeroSteps, _, zeroRun⟩ := file_decrement_zero hw widthPositive h cells_length registers register zero
            segment.result base padding right
          apply prepend_file_result ((TM.reaches_of_zsteps run).trans ⟨zeroSteps, zeroRun⟩)
          exact ih hw.readZero ⟨0, widthPositive⟩ segment.result tailCheck.2 (by
            intro item member r eq
            exact present item (List.mem_cons_of_mem _ member) r eq)
end OpenTuring.RegisterMachine.UnaryController
