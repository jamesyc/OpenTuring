module
import OpenTuring.RegisterMachine.Tree.Checked

open OpenTuring.RegisterMachine

private def rootHalt : ProgramTree 1 := .leaf .halt

private def reachableTree : ProgramTree 1 :=
  .node 3 (.node 2 (.leaf .jmpSib) rootHalt) (.leaf .jmpSib)

private def live (pc : Fin reachableTree.size) := decide (pc.val < 2)
private def entryPC : Fin reachableTree.size := ⟨0, by decide⟩
private def haltPC : Fin reachableTree.size := ⟨1, by decide⟩

private def reached : ProgramTree.CheckedFrom reachableTree live id (fun _ => .halt) entryPC where
  accepted := rfl
  initial := rfl
  closed := by
    intro before after active ran
    have range : before.pc.val < 2 := of_decide_eq_true active
    have which : before.pc = entryPC ∨ before.pc = haltPC := by
      have values : before.pc.val = 0 ∨ before.pc.val = 1 := by omega
      exact values.imp Fin.ext Fin.ext
    rcases which with zero | one
    · have instruction : reachableTree.programWithFallback id (fun _ => .halt) before.pc = .jmp haltPC := by rw [zero]; rfl
      simp [step, instruction] at ran
      subst after
      rfl
    · have instruction : reachableTree.programWithFallback id (fun _ => .halt) before.pc = .halt := by rw [one]; rfl
      simp [step, instruction] at ran

example : reachableTree.resolutionError? = some (.unresolved 2 [true]) := rfl

example (regs : Fin 1 → Nat) {n : Nat} {out : State (Fin 1) (Fin reachableTree.size)}
    (ran : OpenTuring.PartialRun.advance (step (reachableTree.programWithFallback id (fun _ => .halt))) ⟨entryPC, regs⟩ n = some out) :
    reachableTree.instruction? id out.pc.val = some (reachableTree.programWithFallback id (fun _ => .halt) out.pc) :=
  reached.run_resolves regs ran

private def increasing : ProgramTree 1 := .branch (.leaf (.inc 0)) (.leaf .halt)
private def compiled : ProgramTree.Checked increasing := ⟨by decide⟩
example : compiled.program (fun _ => (15 : Fin 16)) ⟨0, by decide⟩ =
    .inc 15 ⟨1, by decide⟩ := rfl
example : (ProgramTree.node 99 (.leaf (.halt : DAGPrim 1)) (.leaf .halt)).resolutionError? =
    some .malformedTree := by decide
