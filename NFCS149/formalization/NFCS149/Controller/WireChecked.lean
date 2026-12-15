module

public import NFCS149.Controller.WireGroups

/-! Checked wiring of every reachable logical instruction to the literal
controller. The finite route shapes use the independently checked segments;
the resulting simulation applies to arbitrary supported register stores.
-/

@[expose] public section
namespace NFCS149.Controller.Certificate
open NFCS149.RegisterProgram
open OpenTuring.RegisterMachine

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem site_checked (pc : Label) : checkSite pc = true := by
  let group : Fin 69 := ⟨pc.val / 32, by have h := pc.isLt; omega⟩
  have checked := List.all_eq_true.mp (groups_checked group) (pc.val % 32)
    (by simp only [List.mem_range]; omega)
  have index : group.val * 32 + pc.val % 32 = pc.val := by dsimp only [group]; omega
  simp only [index, pc.isLt, ↓reduceDIte] at checked
  exact checked

private theorem routes_valid (pc : Label) {i : Instruction (Fin 8) Label}
    (instruction : program pc = i) : (siteRoutes pc).Valid (mask pc) i := by
  subst i
  exact ((siteRoutes pc).check_iff _ _).mp (Bool.and_eq_true_iff.mp (site_checked pc)).2

theorem wiring : Wiring program word mask where
  supports pc := Instruction.checkSupport_sound mask pc (program pc)
    (Bool.and_eq_true_iff.mp (site_checked pc)).1
  selectors pc := by
    unfold OpenTuring.RegisterMachine.UnaryController.SelectorCorrect
    cases instruction : program pc with
    | halt => trivial
    | jmp next => exact Bool.false_ne_true (routes_valid pc instruction)
    | inc register next =>
        change (word pc).1 = hardware.chainI (register.val + 2)
        rw [Arithmetic.chainI_register]
        exact eq_of_beq (routes_valid pc instruction).1
    | decNZ register zero positive =>
        change (word pc).1 = hardware.chainD (register.val + 2)
        rw [Arithmetic.chainD_register]
        exact eq_of_beq (routes_valid pc instruction).1
  increment pc register next instruction :=
    ⟨positiveRoute pc, checkRoute_of_shape _ _ _ _ _ _
      (routes_valid pc instruction).2 (positive_segments_checked pc)⟩
  decrementZero pc register zero positive instruction :=
    ⟨zeroRoute pc, checkRoute_of_shape _ _ _ _ _ _
      (routes_valid pc instruction).2.1 (zero_segments_checked pc)⟩
  decrementPositive pc register zero positive instruction allowed :=
    ⟨positiveRoute pc, checkRoute_of_shape _ _ _ _ _ _
      ((routes_valid pc instruction).2.2 allowed) (positive_segments_checked pc)⟩

/-- The controller's cold route is separately checked at the literal boot
window. Its use for the blank run still requires the missing-register startup
normalization, since this route theorem uses complete eight-register frames. -/
theorem cold_route_shape : checkRouteWith (fun _ => true) (mask coldEntry)
    127 39 598 (finish coldEntry) coldRoute = true := by rfl

theorem cold_route_checked : checkRoute (mask coldEntry)
    127 39 598 (finish coldEntry) coldRoute = true :=
  checkRoute_of_shape _ _ _ _ _ _ cold_route_shape (indexedRoute_checked _)

end NFCS149.Controller.Certificate
