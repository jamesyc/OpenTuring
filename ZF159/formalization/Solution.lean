module
public import ZF159
public import ZF159.Statement

@[expose] public section
namespace ZF159
open OpenTuring.Machine.Binary.Terminal

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem rows_agree (q : Fin 159) (b : Bool) :
    Literal.lookup q b = ((machine.trans q b).write, displacement (machine.trans q b).dir,
      (machine.trans q b).next) := by
  revert q b
  decide +kernel

theorem run_agrees (n : Nat) :
    Literal.run n = let c := machine.steps n Config.init;
                     (c.state, c.head, c.tape) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Literal.tick (Literal.run n) = _
    rw [ih, TM.steps_succ']
    generalize machine.steps n Config.init = c
    rcases c with ⟨_ | q,x,tape⟩
    · rfl
    · simp only [Literal.tick, TM.step, rows_agree]
      rfl

theorem startup_control :
    (Literal.run 42726).1 = some 88 ∧ (Literal.run 42726).2.1 = -8 := by
  rw [run_agrees, boot_exact]
  exact ⟨rfl, rfl⟩

theorem blank_tape_nonhalting (n : Nat) : (Literal.run n).1 ≠ none := by
  rw [run_agrees]
  exact fun stopped => nonhalting ⟨n, stopped⟩

theorem table_agrees : literalTable = machine.partialTable := by
  funext q b
  unfold literalTable
  rw [rows_agree]
  generalize e : machine.trans q b = t
  simp only [TM.partialTable,e,Transition.toAction]
  cases t.dir <;> rfl

open OpenTuring.Logic.Membership OpenTuring.Theory.ZF in
theorem independent :
    ∃ H, RepresentsHalting H ∧ ¬ Provable H ∧ ¬ Provable (Neg H) := by
  refine ⟨H159,⟨closed,?_⟩,two_sided_independence⟩
  intro V E s
  rw [table_agrees]
  exact reads_history E s

end ZF159
