module
import OpenTuring.Search.CommandPlans.Framing

set_option warningAsError true
assert_not_imported Foundation.FirstOrder.Arithmetic.Basic OpenTuring.Theory.NF.Axioms
  OpenTuring.Theory.ZF.Axioms

open OpenTuring.Search.ProofCommands

private def rows : Rows := ⟨fun _ _ _ => [0], 1, fun _ _ => rfl⟩
private def implication (a b : Nat) := a + b + 1
private def gain (rank : Nat) := rank + 2

private theorem generate_length (cache parameter rank : Nat) :
    (rows.generate cache parameter rank).length = rank + 1 := by
  induction rank generalizing cache with
  | zero => rfl
  | succ rank ih =>
      rw [Rows.generate, List.length_append, ih]
      rfl

private theorem length_step (s : State) (command : Command) :
    (step rows implication s command).stack.length = command.nextLength gain s.stack.length := by
  cases command <;> simp only [step, feed, Command.nextLength, List.length_tail,
    List.length_append, List.length_cons, generate_length, gain] <;> omega

-- The appended value may itself be the alarm. No plan observes that value.
example (s : State) (word : Nat) :
    Hit rows implication 2 (appendStack s [2]) (plan gain s.stack.length word).word ↔
      Hit rows implication 2 s (plan gain s.stack.length word).word :=
  plan_hit_append rows implication gain length_step 2 s [2] word

example (s : State) (bottom word : Nat) :
    (run rows implication (appendStack s [bottom]) (plan gain s.stack.length word).word).cache = bottom := by
  rw [(plan_exhausts rows implication gain length_step s bottom word).1]
