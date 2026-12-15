module
import OpenTuring.RegisterMachine.Tree.NatExecution

open OpenTuring OpenTuring.RegisterMachine
open OpenTuring.RegisterMachine.ProgramTree (NatExecution)

-- Two registers and a deliberately non-halting fallback. A zero test breaks
-- to the clear instruction; a positive test continues around the loop.
private def countdown : ProgramTree 2 :=
  .node 2 (.leaf (.dec 1)) (.leaf (.continueTo 1))

private def root : ProgramTree 2 :=
  .node 4 countdown (.node 2 (.leaf (.clrDec 0)) (.leaf .halt))

private abbrev fallback : Program (Fin 2) (Fin root.size) := fun pc => .jmp pc

private theorem drain (regs : Fin 2 → Nat) :
    NatExecution root fallback countdown regs .norm (Store.set regs 1 0) := by
  generalize hz : regs 1 = n
  induction n generalizing regs with
  | zero =>
    rw [← hz, Store.set_same]
    exact NatExecution.nodeLeftBrk1 (NatExecution.decZero rfl rfl 1 hz)
  | succ n ih =>
    have next := ih (Store.set regs 1 n) (by simp [Store.set])
    rw [Store.set_set] at next
    exact NatExecution.nodeSeqContLoop rfl (NatExecution.decSucc rfl rfl hz)
      (NatExecution.continueTo rfl 1 _) next

-- Exercise the resolved exits, not only the conditional subtree propositions.
example (regs : Fin 2 → Nat) :
    NatExecution.Reaches root fallback ⟨⟨0, by decide⟩, regs⟩
      ⟨⟨3, by decide⟩, Store.set (Store.set regs 1 0) 0 0⟩ := by
  have cleared := NatExecution.clrDec (root := root) (fallback := fallback) rfl 0
    (Store.set regs 1 0)
  exact NatExecution.Reaches.trans
    (drain regs [false] ⟨0, by decide⟩ rfl rfl ⟨2, by decide⟩ rfl)
    (cleared [true, false] ⟨2, by decide⟩ rfl rfl ⟨3, by decide⟩ rfl)

example (regs : Fin 2 → Nat) :
    PartialRun.Halts (step (root.programWithFallback id fallback)) ⟨⟨0, by decide⟩, regs⟩ := by
  have run : NatExecution root fallback root regs .halt (Store.set (Store.set regs 1 0) 0 0) :=
    NatExecution.nodeSeqHalt rfl (drain regs)
      (NatExecution.nodeSeqHalt rfl (NatExecution.clrDec rfl 0 _) (NatExecution.halt rfl _))
  exact run [] ⟨0, by decide⟩ rfl rfl

-- No particular layout or initially empty accumulator is required.
private def bank (x y z : Nat) : Fin 3 → Nat := fun i =>
  if i = 2 then x else if i = 0 then y else z

private def copy : ProgramTree 3 :=
  .node 3 (.leaf (.dec 2)) (.node 2 (.leaf (.inc 0)) (.leaf (.incContinue 1 2)))

example (x y z : Nat) :
    NatExecution.Reaches (.node 4 copy (.leaf .halt)) (fun pc => .jmp pc)
      ⟨⟨0, by decide⟩, bank x y z⟩ ⟨⟨3, by decide⟩, bank 0 (y+x) (z+x)⟩ := by
  have ran : NatExecution (.node 4 copy (.leaf .halt)) (fun pc => .jmp pc)
      copy (bank x y z) .norm (bank 0 (y+x) (z+x)) := by
    refine NatExecution.copyTwo rfl rfl 2 0 1 bank (by intros; rfl) ?_ ?_ ?_ x y z
    all_goals
      intros; funext i
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  exact ran [false] ⟨0, by decide⟩ rfl rfl ⟨3, by decide⟩ rfl
