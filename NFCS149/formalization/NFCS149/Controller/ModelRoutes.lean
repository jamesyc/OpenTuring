module

public import NFCS149.Controller.Routes
public import NFCS149.ModelArithmetic
public import OpenTuring.RegisterMachine.ModelSupport
public import OpenTuring.RegisterMachine.RegisterList

/-! Checked controller routes inside arbitrary models of PA.

The finite controller certificate is unchanged. Its window semantics is
instantiated with model-valued tape exteriors, and inserted zero tests use
the same value-independent support masks as the native simulation.
-/

@[expose] public section
namespace NFCS149.Controller.Model

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.RegisterMachine
open OpenTuring.RegisterMachine.UnaryDecoder
open OpenTuring.RegisterMachine.UnaryDecoder.LocalArithmetic
open OpenTuring.Machine.Binary.Terminal.Window

variable {A : Type} [L_arith.Structure A]

noncomputable def registerExterior (padding : A) (registers : Fin 8 → A) : A :=
  onesCodeA A padding (mulA A (ofNatA A 4) (fileCodeA A (List.ofFn registers) (zeroA A)))

noncomputable def entry (state : Fin 149) (head : Fin 50) (address : Nat)
    (padding : A) (registers : Fin 8 → A) (right : A) : A :=
  winCfgA A state (((true :: cells address).take (head.val + 1)).reverse)
    (((true :: cells address).drop (head.val + 1)).headD false)
    (((true :: cells address).drop (head.val + 1)).tail)
    (registerExterior padding registers) right

noncomputable def issued (state : Fin 149) (address : Nat)
    (padding : A) (registers : Fin 8 → A) (right : A) : A :=
  capCode state (List.ofFn registers) padding (listCodeA A (cells address) right)

variable (hPA : A ⊨ PA)
include hPA

theorem entry_state (state : Fin 149) (head : Fin 50) (address : Nat)
    (padding : A) (registers : Fin 8 → A) (right : A) :
    cFstA A (entry state head address padding registers right) = ofNatA A (state.val + 1) := by
  simp only [entry, winCfgA, cFstA, pa_cUnpair_cPair hPA]

theorem issued_state (state : Fin 149) (address : Nat)
    (padding : A) (registers : Fin 8 → A) (right : A) :
    cFstA A (issued state address padding registers right) = ofNatA A (state.val + 1) := by
  simp only [issued, capCode, cfgRC, cFstA, pa_cUnpair_cPair hPA]

theorem entry_active (state : Fin 149) (head : Fin 50) (address : Nat)
    (padding : A) (registers : Fin 8 → A) (right : A) :
    cFstA A (entry state head address padding registers right) ≠ zeroA A := by
  rw [entry_state hPA]
  exact pa_ofNat_succ_ne_zero hPA state.val

theorem issued_active (state : Fin 149) (address : Nat)
    (padding : A) (registers : Fin 8 → A) (right : A) :
    cFstA A (issued state address padding registers right) ≠ zeroA A := by
  rw [issued_state hPA]
  exact pa_ofNat_succ_ne_zero hPA state.val

theorem entry_zero (state : Fin 149) (address : Nat)
    (padding : A) (registers : Fin 8 → A) (right : A) :
    entry state 0 address padding registers right =
      ModelArithmetic.controllerCode state (List.ofFn registers) padding
        (listCodeA A (cells address) right) := by
  have nonempty : ∃ bit rest, cells address = bit :: rest := by
    cases eq : cells address with
    | nil => have length := cells_length address; simp [eq] at length
    | cons bit rest => exact ⟨bit, rest, rfl⟩
  obtain ⟨bit, rest, contents⟩ := nonempty
  simp [entry, contents, winCfgA_eq_cfgRC hPA, listCodeA_cons hPA,
    listCodeA_nil hPA, ModelArithmetic.controllerCode, registerExterior,
    onesCodeA_succ_left hPA]

private theorem segment_finish (target : Fin 149) (address : Nat)
    (padding : A) (registers : Fin 8 → A) (right : A) :
    winCfgA A target [] true (cells address) (registerExterior padding registers) right =
      issued target address padding registers right := by
  rw [winCfgA_eq_cfgRC hPA, listCodeA_nil hPA, listCodeA_cons hPA]
  rfl

/-- Every finite replay retains its genuine first transition in each PA model. -/
theorem segment_reaches (segment : Segment) (checked : segment.check = true)
    (bound : segment.target < 149) (padding : A) (registers : Fin 8 → A) (right : A) :
    ArithReachPos A machine
      (entry segment.state segment.head segment.address padding registers right)
      (issued ⟨segment.target, bound⟩ segment.result padding registers right) := by
  obtain ⟨bit, rest, contents⟩ := segment.right_nonempty cells_length
  have replay : twRun1 machine OpenTuring.RegisterMachine.UnaryController.atCap segment.duration segment.state segment.left (bit :: rest) =
      some (⟨segment.target, bound⟩, [], true :: cells segment.result) := by
    simpa only [OpenTuring.RegisterMachine.UnaryController.Segment.check, bound, ↓reduceDIte, decide_eq_true_eq, contents] using checked
  have ran := twRun1_arithFirstStep hPA machine (registerExterior padding registers) right
    OpenTuring.RegisterMachine.UnaryController.atCap segment.duration replay
  rw [segment_finish hPA] at ran
  change ArithReachPos A machine
    (winCfgA A segment.state segment.left (segment.right.headD false) segment.right.tail
      (registerExterior padding registers) right) _
  simpa only [ArithReachPos, contents, List.headD_cons, List.tail_cons] using ran

theorem segment_halts (segment : Segment) (checked : segment.check = true)
    (terminal : segment.target = 149) (padding : A) (registers : Fin 8 → A) (right : A) :
    ArithHaltsFrom A machine
      (entry segment.state segment.head segment.address padding registers right) := by
  obtain ⟨bit, rest, contents⟩ := segment.right_nonempty cells_length
  have replay : twRunHalt machine segment.duration segment.state segment.left (bit :: rest) = true := by
    simpa only [OpenTuring.RegisterMachine.UnaryController.Segment.check, terminal, Nat.lt_irrefl, ↓reduceDIte,
      beq_self_eq_true, Bool.true_and, contents] using checked
  have ran := twRunHalt_arithSound hPA machine (registerExterior padding registers) right
    segment.duration replay
  change ArithHaltsFrom A machine
    (winCfgA A segment.state segment.left (segment.right.headD false) segment.right.tail
      (registerExterior padding registers) right)
  simpa only [contents, List.headD_cons, List.tail_cons] using ran

theorem increment_issued (registers : Fin 8 → A) (register : Fin 8)
    (address : Nat) (padding right : A) :
    ArithReachPos A machine
      (issued (Arithmetic.incrementState register) address padding registers right)
      (entry 25 0 address (succA A padding)
        (OpenTuring.Store.set registers register (succA A (registers register))) right) := by
  have ran := ModelArithmetic.increment hPA (regPrefix registers register)
    (regSuffix registers register) (registers register) padding
    (listCodeA A (cells address) right) (by rw [regPrefix_length]; omega)
  have reached : ArithReach A machine
      (issued (Arithmetic.incrementState register) address padding registers right)
      (entry 25 0 address (succA A padding)
        (OpenTuring.Store.set registers register (succA A (registers register))) right) := by
    rw [entry_zero hPA]
    simpa only [issued, regPrefix_length, Arithmetic.chainI_register,
      ← ofFn_split, ← ofFn_updateReg] using ran
  apply arithReachPos_of_ne hPA reached
  intro same
  have states := congrArg (cFstA A) same
  rw [issued_state hPA, entry_state hPA] at states
  have indices := pa_ofNat_inj hPA states
  have fits := register.isLt
  simp only [Arithmetic.incrementState] at indices
  omega

theorem decrement_positive_issued (registers : Fin 8 → A) (register : Fin 8)
    (value : A) (positive : registers register = succA A value)
    (address : Nat) (padding right : A) :
    ArithReachPos A machine
      (issued (Arithmetic.decrementState register) address padding registers right)
      (entry 25 0 address (succA A padding) (OpenTuring.Store.set registers register value) right) := by
  have ran := ModelArithmetic.decrement_positive hPA (regPrefix registers register)
    (regSuffix registers register) value padding (listCodeA A (cells address) right)
    (by rw [regPrefix_length]; omega)
  rw [← positive] at ran
  have reached : ArithReach A machine
      (issued (Arithmetic.decrementState register) address padding registers right)
      (entry 25 0 address (succA A padding) (OpenTuring.Store.set registers register value) right) := by
    rw [entry_zero hPA]
    simpa only [issued, regPrefix_length, Arithmetic.chainD_register,
      ← ofFn_split, ← ofFn_updateReg] using ran
  apply arithReachPos_of_ne hPA reached
  intro same
  have states := congrArg (cFstA A) same
  rw [issued_state hPA, entry_state hPA] at states
  have indices := pa_ofNat_inj hPA states
  have fits := register.isLt
  simp only [Arithmetic.decrementState] at indices
  omega

theorem decrement_zero_issued (registers : Fin 8 → A) (register : Fin 8)
    (zero : registers register = zeroA A) (address : Nat) (padding right : A) :
    ArithReachPos A machine
      (issued (Arithmetic.decrementState register) address padding registers right)
      (entry 26 0 address padding registers right) := by
  have ran := ModelArithmetic.decrement_zero hPA (regPrefix registers register)
    (regSuffix registers register) padding (listCodeA A (cells address) right)
    (by rw [regPrefix_length]; omega)
  have file : regPrefix registers register ++ zeroA A :: regSuffix registers register =
      List.ofFn registers := by rw [← zero, ← ofFn_split]
  have reached : ArithReach A machine
      (issued (Arithmetic.decrementState register) address padding registers right)
      (entry 26 0 address padding registers right) := by
    rw [entry_zero hPA]
    simpa only [issued, regPrefix_length, Arithmetic.chainD_register, file] using ran
  apply arithReachPos_of_ne hPA reached
  intro same
  have states := congrArg (cFstA A) same
  rw [issued_state hPA, entry_state hPA] at states
  have indices := pa_ofNat_inj hPA states
  have fits := register.isLt
  simp only [Arithmetic.decrementState] at indices
  omega

omit hPA in
def RouteResult (finish : Option (Fin 149 × Nat)) (start padding : A)
    (registers : Fin 8 → A) (right : A) : Prop :=
  match finish with
  | some (state, address) => ArithReach A machine start (issued state address padding registers right)
  | none => ArithHaltsFrom A machine start

private theorem prepend_result {finish : Option (Fin 149 × Nat)} {start middle padding : A}
    {registers : Fin 8 → A} {right : A} (initialRun : ArithReach A machine start middle)
    (suffix : RouteResult finish middle padding registers right) :
    RouteResult finish start padding registers right := by
  cases finish with
  | none => exact arithHaltsFrom_of_reach hPA initialRun suffix
  | some finish => exact arithReach_trans hPA initialRun suffix

/-- Reuse the complete checked route at arbitrary model-valued register lengths. -/
theorem route_sound (support : Fin 8 → Bool) (route : Route)
    (state : Fin 149) (head : Fin 50) (address : Nat) (finish : Option (Fin 149 × Nat))
    (checked : checkRoute support state head address finish route = true)
    (registers : Fin 8 → A) (supported : ArithSupported support registers)
    (padding right : A) :
    RouteResult finish (entry state head address padding registers right) padding registers right := by
  induction route generalizing state head address with
  | nil => simp [checkRoute, checkRouteWith, OpenTuring.RegisterMachine.UnaryController.checkRouteWith] at checked
  | cons item rest ih =>
      rcases item with ⟨segment, extra⟩
      simp only [checkRoute, checkRouteWith, OpenTuring.RegisterMachine.UnaryController.checkRouteWith, Bool.and_eq_true, beq_iff_eq] at checked
      obtain ⟨⟨⟨⟨segmentCheck, stateEq⟩, headEq⟩, addressEq⟩, tailCheck⟩ := checked
      subst state
      subst head
      subst address
      cases extra with
      | none =>
          cases finish with
          | none =>
              simp only [Bool.and_eq_true, beq_iff_eq] at tailCheck
              exact segment_halts hPA segment segmentCheck tailCheck.2 padding registers right
          | some finish =>
              rcases finish with ⟨target, result⟩
              simp only [Bool.and_eq_true, beq_iff_eq] at tailCheck
              have targetEq : segment.target = target.val := tailCheck.2.1
              have resultEq : segment.result = result := tailCheck.2.2
              have bound : segment.target < 149 := targetEq ▸ target.isLt
              obtain ⟨middle, first, rest⟩ :=
                segment_reaches hPA segment segmentCheck bound padding registers right
              have targetFin : (⟨segment.target, bound⟩ : Fin 149) = target := Fin.ext targetEq
              rw [targetFin, resultEq] at rest
              exact arithReach_trans hPA (arithReach_single hPA first) rest
      | some register =>
          simp only [Bool.and_eq_true, beq_iff_eq] at tailCheck
          have targetEq : segment.target = register.val + 17 := by
            have selected := tailCheck.1.1
            change segment.target = (hardware.chainD (register.val + 2)).val at selected
            rw [Arithmetic.chainD_register] at selected
            exact selected
          have zero : registers register = zeroA A := supported register (by
            cases eq : support register with
            | false => rfl
            | true => have impossible := tailCheck.1.2; simp [eq] at impossible)
          have bound : segment.target < 149 := by rw [targetEq]; have h := register.isLt; omega
          obtain ⟨middle, first, restRun⟩ :=
            segment_reaches hPA segment segmentCheck bound padding registers right
          have targetFin : (⟨segment.target, bound⟩ : Fin 149) =
              Arithmetic.decrementState register := Fin.ext targetEq
          rw [targetFin] at restRun
          obtain ⟨afterZero, zeroStep, zeroRest⟩ :=
            decrement_zero_issued hPA registers register zero segment.result padding right
          apply prepend_result hPA
            (arithReach_trans hPA (arithReach_single hPA first)
              (arithReach_trans hPA restRun
                (arithReach_trans hPA (arithReach_single hPA zeroStep) zeroRest)))
          exact ih 26 0 segment.result tailCheck.2

end NFCS149.Controller.Model
