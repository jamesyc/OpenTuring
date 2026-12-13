module
import OpenTuring.RegisterMachine.Tree.NormalizeNop

set_option warningAsError true in
assert_not_imported OpenTuring.RegisterMachine.ModelArithmetic

open OpenTuring.RegisterMachine

private def safe : ProgramTree 2 :=
  .branch (.leaf (.breakTo 0)) (.branch (.leaf (.inc 0)) (.leaf .halt))

example : safe.safeNop false = true := rfl
example : safe.normalizeNop.wellFormed = true := rfl

example (mapReg : Fin 2 → Fin 2) : safe.normalizeNop.programWithFallback mapReg (fun _ => .halt) = safe.programWithFallback mapReg (fun _ => .halt) :=
  eq_of_heq (safe.normalizeNop_program rfl mapReg (fun _ => .halt))

example (mapReg : Fin 2 → Fin 2) : safe.normalizeNop.instruction? mapReg 1 =
    some (.inc (mapReg 0) ⟨2, by decide⟩) := rfl

-- This right child advances out of its parent, so changing it would lose the jump.
private def unsafeTree : ProgramTree 0 :=
  .branch (.branch (.leaf .halt) (.leaf (.breakTo 0))) (.leaf .halt)

example : unsafeTree.safeNop false = false := rfl
example : unsafeTree.instruction? id 1 = some (.jmp ⟨2, by decide⟩) := rfl
example : unsafeTree.normalizeNop.instruction? id 1 = none := rfl

example : ProgramTree.safeNop (.leaf (.breakTo 0) : ProgramTree 0) false = false := rfl
