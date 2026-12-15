module

public import NFCS149.BootFrame
public import NFCS149.Controller.PrefixSimulation
public import NFCS149.Controller.FileInstallation
public import NFCS149.Controller.WireChecked
public import NFCS149.NativeStartup
public import NFCS149.InstalledStartup

/-! From the blank native tape to a complete eight-register ordinary epoch.
The cold phase uses a seven-block frame with a guarded ghost coordinate. Its
first genuine W selection is executed by the exceptional installation theorem,
after which the complete controller simulation applies. -/
@[expose] public section
namespace NFCS149.PhysicalStartup
open OpenTuring OpenTuring.RegisterMachine OpenTuring.RegisterMachine.Macros
open OpenTuring.Machine.Binary.Terminal OpenTuring.Encoding.Pairing
open NFCS149.RegisterProgram NFCS149.RegisterMacros
open NFCS149.Controller.Certificate

private theorem prefix_bank (o t r b c l s w : Nat) :
    Controller.Prefix.prefixFile (bank o t r b c l s w) = [o,t,r,b,c,l,s] := rfl

private theorem full_bank (o t r b c l s w : Nat) :
    List.ofFn (bank o t r b c l s w) = [o,t,r,b,c,l,s,w] := rfl

abbrev coldStore := bank 0 0 9 0 30 0 49 1
abbrev firstStore := bank 0 0 0 0 NativeStartup.cacheAtFirstWord 0
  (Cantor.pack ColdStack.beforeBorrow 49) 1
abbrev installedStore := bank 0 0 0 0 NativeStartup.cacheAtFirstWord 0
  (Cantor.pack ColdStack.beforeBorrow 49 - 1) 0
abbrev epochStore := bank 0 0 0 0 0 0 (Cantor.pair 3 0) 2

private theorem cold_supported : Supported (mask coldEntry) coldStore := by
  unfold Supported SupportedValue
  decide +kernel
private theorem cold_active : program coldEntry ≠ .halt := by
  rw [MacroCertificate.coldEntry_eq, MacroCertificate.instruction_2011]
  intro bad
  cases bad

private theorem first_active : program (label 8) ≠ .halt := by
  rw [MacroCertificate.instruction_8]
  intro bad
  cases bad

private theorem installed_active : program (label 9) ≠ .halt := by
  rw [MacroCertificate.instruction_9]
  intro bad
  cases bad

/-- The finite startup replay and its checked cold controller route give an
actual seven-block frame with a supported, positive virtual W coordinate. -/
theorem blank_to_cold : ∃ c, machine.Reaches Config.init c ∧
    Controller.Prefix.frame program word mask ⟨coldEntry, coldStore⟩ c := by
  obtain ⟨base, bootRun⟩ := native_boot_frame
  have controller := Controller.Prefix.route_sound (mask coldEntry) coldRoute 127 39 598
    (Controller.finish program word coldEntry) cold_route_checked coldStore cold_supported rfl
    base 442 bootSuffix
  have controllerRun : ∃ k, 0 < k ∧ machine.steps k
      (Controller.fileEntry 127 39 598 base 442 bootRegisters bootSuffix).toConfig =
      (Controller.Prefix.issued (word coldEntry).1 (word coldEntry).2 base 442 coldStore bootSuffix).toConfig := by
    simpa only [Controller.finish, OpenTuring.RegisterMachine.UnaryController.finish, cold_active, ite_false, Controller.Prefix.RouteResult, OpenTuring.RegisterMachine.UnaryController.Prefix.RouteResult,
      Controller.FileRouteResult, OpenTuring.RegisterMachine.UnaryController.FileRouteResult, Controller.Prefix.entry, OpenTuring.RegisterMachine.UnaryController.Prefix.entry, Controller.Prefix.issued, OpenTuring.RegisterMachine.UnaryController.Prefix.issued,
      coldStore, prefix_bank, bootRegisters] using controller
  obtain ⟨k, _, controllerRun⟩ := controllerRun
  refine ⟨_, (show machine.Reaches Config.init
    (Controller.fileEntry 127 39 598 base 442 bootRegisters bootSuffix).toConfig from
      ⟨431118, bootRun⟩).trans ⟨k, controllerRun⟩, cold_supported, rfl, ?_⟩
  exact ⟨base, 442, bootSuffix, by decide, rfl⟩

/-- Astronomical native row generation lifts through the partial seven-block
representation, stopping exactly at the missing W decrement selector. -/
theorem blank_to_first_word : ∃ c, machine.Reaches Config.init c ∧
    Controller.Prefix.frame program word mask ⟨label 8, firstStore⟩ c := by
  obtain ⟨c, start, related⟩ := blank_to_cold
  obtain ⟨d, run, result⟩ := Controller.Prefix.lift_finite wiring related
    NativeStartup.cold_to_first_word_ghost_one
  exact ⟨d, start.trans run, result⟩

private theorem full_entry (state : Fin 149) (head : Fin 50) (address : Nat)
    (base : Int) (padding : Nat) (registers : Fin 8 → Nat) (right : List Bool) :
    Controller.entry state head address base padding registers right =
      Controller.fileEntry state head address base padding (List.ofFn registers) right := rfl

/-- The absent W block can be installed above any positive saved-stack
value, followed by its already checked positive controller return route. -/
theorem install_at_first (cache stack : Nat) (positive : 0 < stack) {c : Config 149}
    (represented : Controller.Prefix.frame program word mask
      ⟨label 8, bank 0 0 0 0 cache 0 stack 1⟩ c) :
    ∃ d, machine.Reaches c d ∧ Controller.frame program word mask
      ⟨label 9, bank 0 0 0 0 cache 0 (stack - 1) 0⟩ d := by
  have supported := represented.1
  have physical : ∃ base padding right, 0 < padding ∧
      c = (Controller.Prefix.issued (word (label 8)).1 (word (label 8)).2
        base padding (bank 0 0 0 0 cache 0 stack 1) right).toConfig := by
    have live := represented.2.2
    rw [ite_eq_right first_active] at live
    exact live
  obtain ⟨base, padding, right, paddingPositive, rfl⟩ := physical
  have selector : (word (label 8)).1 = 24 := by
    simpa only [OpenTuring.RegisterMachine.UnaryController.SelectorCorrect, MacroCertificate.instruction_8,
      show OpenTuring.RegisterMachine.UnaryController.zeroSelector hardware (7 : Fin 8) = 24 from by decide +kernel] using wiring.selectors (label 8)
  have stackPositive : 0 < (bank 0 0 0 0 cache 0 stack 1) 6 := positive
  have stackAllowed := supported.allowed_of_positive 6 stackPositive
  have wordAllowed := supported.allowed_of_positive 7 (show 0 < (bank 0 0 0 0 cache 0 stack 1) 7 from Nat.zero_lt_one)
  have lowered := (supported.update_allowed 6 (stack - 1)
    stackAllowed).update_allowed 7 0 wordAllowed
  have post : Supported (mask (label 8)) (bank 0 0 0 0 cache 0 (stack - 1) 0) := by
    erw [set_S, set_W] at lowered
    exact lowered
  have inclusion : MaskLe (mask (label 8)) (mask (label 9)) := by
    have valid := wiring.supports (label 8)
    rw [MacroCertificate.instruction_8] at valid
    exact valid.2 wordAllowed
  have restore : stack - 1 + 1 =
      stack := Nat.sub_add_cancel (Nat.succ_le_of_lt positive)
  have install := Controller.file_install_W [0,0,0,0,cache,0] rfl
    (stack - 1) padding paddingPositive (word (label 8)).2 base right
  have installed : ∃ k, 0 < k ∧ machine.steps k
      (Controller.Prefix.issued (word (label 8)).1 (word (label 8)).2 base padding (bank 0 0 0 0 cache 0 stack 1) right).toConfig =
      (Controller.entry 25 0 (word (label 8)).2 base padding (bank 0 0 0 0 cache 0 (stack - 1) 0) right).toConfig := by
    simpa only [selector, Controller.Prefix.issued, OpenTuring.RegisterMachine.UnaryController.Prefix.issued, prefix_bank, full_entry, full_bank, List.cons_append, List.nil_append, restore] using install
  obtain ⟨first, _, installed⟩ := installed
  obtain ⟨route, checked⟩ := wiring.decrementPositive (label 8) 7 (label 14) (label 9)
    MacroCertificate.instruction_8 wordAllowed
  have routed := Controller.route_sound (mask (label 8)) route 25 0 (word (label 8)).2
    (Controller.finish program word (label 9)) checked (bank 0 0 0 0 cache 0 (stack - 1) 0) post base padding right
  have routeRun : ∃ k, 0 < k ∧ machine.steps k
      (Controller.entry 25 0 (word (label 8)).2 base padding (bank 0 0 0 0 cache 0 (stack - 1) 0) right).toConfig =
      (Controller.issued (word (label 9)).1 (word (label 9)).2 base padding (bank 0 0 0 0 cache 0 (stack - 1) 0) right).toConfig := by
    have endpoint : Controller.finish program word (label 9) = some (word (label 9)) :=
      ite_eq_right installed_active
    rw [endpoint] at routed
    exact routed
  obtain ⟨last, _, routeRun⟩ := routeRun
  refine ⟨_, (show machine.Reaches _ _ from ⟨first, installed⟩).trans ⟨last, routeRun⟩, post.mono inclusion, ?_⟩
  dsimp only [State.pc, State.regs]
  rw [ite_eq_right installed_active]
  exact ⟨base, padding, right, rfl⟩

/-- The first actual W decrement installs W=0 and borrows one S unit. The
positive return route then enters the complete eight-register simulation. -/
theorem blank_to_installed : ∃ c, machine.Reaches Config.init c ∧
    Controller.frame program word mask ⟨label 9, installedStore⟩ c := by
  obtain ⟨c, start, represented⟩ := blank_to_first_word
  obtain ⟨d, run, related⟩ := install_at_first NativeStartup.cacheAtFirstWord
    (Cantor.pack ColdStack.beforeBorrow 49) ColdStack.beforeBorrow_positive represented
  exact ⟨d, start.trans run, related⟩

/-- The blank machine reaches the first ordinary eight-register refill epoch. -/
theorem blank_to_epoch : ∃ c, machine.Reaches Config.init c ∧
    Controller.frame program word mask ⟨label 8, epochStore⟩ c := by
  obtain ⟨c, start, represented⟩ := blank_to_installed
  obtain ⟨n, native⟩ := InstalledStartup.installed_to_epoch NativeStartup.cacheAtFirstWord
  obtain ⟨k, d, _, run, related⟩ := wiring.segmentSimulation.lift_run represented native
  exact ⟨d, start.trans (reaches_of_advance machine run), related⟩

/-- Both directions of the exact native/register halting bridge include the
complete exceptional startup, beginning from the actual blank tape. -/
theorem halts_iff_epoch : machine.Halts ↔
    PartialRun.Halts (step program) ⟨label 8, epochStore⟩ := by
  obtain ⟨c, reached, represented⟩ := blank_to_epoch
  exact (TM.halts_iff_haltsFrom_of_reaches reached).trans (wiring.haltsFrom_iff represented)

end NFCS149.PhysicalStartup
