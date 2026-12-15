module
public import OpenTuring.Search.CommandPlans
public import OpenTuring.Search.ProofCommands.Observation

/-! A finite command plan preserves an appended stack frame until its final
pop. An appended bottom value is exposed by that final pop and is never
observed by the same plan. The facts are generic in the row family and alarm. -/
@[expose] public section
namespace OpenTuring.Search.ProofCommands
open OpenTuring.Encoding.Pairing.Cantor

/-- Reconstruction of the complete command word from its two decoded fields. -/
theorem encode_decode (n : Nat) : (decodeCommand n).encode (unread n) = n := by
  have outer := pair_unpair n
  have inner := pair_unpair (unpairRight n)
  change pair (unpairLeft n) (unpairRight n) = n at outer
  change pair (unpairLeft (unpairRight n)) (unpairRight (unpairRight n)) = unpairRight n at inner
  cases shape : unpairLeft n with
  | zero => simpa only [decodeCommand, shape, Command.encode, Command.tag,
      Command.immediate, unread, inner] using outer
  | succ tag =>
      cases tag with
      | zero => simpa only [decodeCommand, shape, Command.encode, Command.tag,
          Command.immediate, unread, inner] using outer
      | succ rank => simpa only [decodeCommand, shape, Command.encode, Command.tag,
          Command.immediate, unread, inner] using outer

def appendStack (s : State) (suffix : List Nat) : State := {s with stack := s.stack ++ suffix}

@[simp] theorem appendStack_nil (s : State) : appendStack s [] = s := by
  cases s
  simp only [appendStack, List.append_nil]

variable (rows : Rows) (imp : Nat → Nat → Nat)

/-- A non-stopping command cannot read the appended stack suffix. -/
theorem appendStack_step (s : State) (suffix : List Nat) (command : Command)
    (continues : command.stops s.stack.length = false) :
    step rows imp (appendStack s suffix) command = appendStack (step rows imp s command) suffix := by
  rcases s with ⟨top, values, cache, parameter⟩
  cases command with
  | pop immediate =>
      cases values with
      | nil => simp [Command.stops] at continues
      | cons head tail => rfl
  | compare immediate =>
      cases values with
      | nil => simp [Command.stops] at continues
      | cons head tail => rfl
  | emit immediate rank =>
      cases shape : rows.generate cache (parameter + immediate) rank with
      | nil => simp only [step, feed, appendStack, shape, List.nil_append,
          List.cons_append, List.tail_cons, List.headD_cons]
      | cons head tail => simp only [step, feed, appendStack, shape, List.cons_append,
          List.tail_cons, List.headD_cons, List.append_assoc]

/-- Separate the present observation and the remaining command suffix. -/
theorem not_hit_cons_iff (goal : Nat) (s : State) (command : Command) (word : Word) :
    ¬Hit rows imp goal s (command :: word) ↔
      (∀ immediate, command = .pop immediate → s.cache ≠ goal) ∧
      ¬Hit rows imp goal (step rows imp s command) word := by
  rw [hit_cons_iff, not_or]
  constructor
  · rintro ⟨current, rest⟩
    exact ⟨fun immediate same observed => current ⟨immediate, same, observed⟩, rest⟩
  · rintro ⟨current, rest⟩
    exact ⟨fun ⟨immediate, same, observed⟩ => current immediate same observed, rest⟩

/-- The extra pop exposes the first framed value, without observing it. -/
theorem run_pops_append (s : State) (suffix : List Nat) :
    run rows imp (appendStack s suffix) (pops (s.stack.length + 1)) =
      ⟨s.top, suffix.tail, suffix.headD 0, s.parameter⟩ := by
  rcases s with ⟨top, values, cache, parameter⟩
  induction values generalizing cache with
  | nil => rfl
  | cons head tail ih =>
      simpa only [List.length_cons, pops, List.replicate_succ, run, step,
        appendStack, List.cons_append, feed, List.tail_cons, List.headD_cons, Nat.add_zero] using ih head

/-- The drain observes exactly the same incoming caches with any appended
suffix. Its last command ends before observing the newly exposed value. -/
theorem hit_pops_append (goal : Nat) (s : State) (suffix : List Nat) :
    Hit rows imp goal (appendStack s suffix) (pops (s.stack.length + 1)) ↔
      Hit rows imp goal s (pops (s.stack.length + 1)) := by
  rcases s with ⟨top, values, cache, parameter⟩
  induction values generalizing cache with
  | nil =>
      rw [show pops (([] : List Nat).length + 1) = [.pop 0] from rfl,
        hit_cons_iff, hit_cons_iff]
      exact or_congr Iff.rfl (iff_of_false (not_hit_nil rows imp goal _) (not_hit_nil rows imp goal _))
  | cons head tail ih =>
      rw [show pops ((head :: tail).length + 1) = .pop 0 :: pops (tail.length + 1) from rfl,
        hit_cons_iff, hit_cons_iff]
      exact or_congr Iff.rfl (ih head)

variable (gain : Nat → Nat)
  (length_step : ∀ s command, (step rows imp s command).stack.length = command.nextLength gain s.stack.length)

include length_step

/-- Command plans do not observe any suffix beneath their initial ordinary
stack. This includes the bottom marker used by native refill schedulers. -/
theorem plan_hit_append (goal : Nat) (s : State) (suffix : List Nat) (word : Nat) :
    Hit rows imp goal (appendStack s suffix) (plan gain s.stack.length word).word ↔
      Hit rows imp goal s (plan gain s.stack.length word).word := by
  induction word using Nat.strongRecOn generalizing s with
  | ind word ih =>
      by_cases zero : word = 0
      · subst word
        rw [plan_zero]
        exact hit_pops_append rows imp goal s suffix
      · rw [plan_nonzero gain s.stack.length zero]
        by_cases stop : (decodeCommand word).stops s.stack.length = true
        · simp only [stop, ite_true]
          rw [hit_cons_iff, hit_cons_iff]
          exact or_congr Iff.rfl (iff_of_false (not_hit_nil rows imp goal _) (not_hit_nil rows imp goal _))
        · have continues : (decodeCommand word).stops s.stack.length = false := Bool.eq_false_iff.mpr stop
          simp only [continues, Bool.false_eq_true, ite_false]
          rw [hit_cons_iff, hit_cons_iff]
          apply or_congr Iff.rfl
          rw [appendStack_step rows imp s suffix _ continues, ← length_step s (decodeCommand word)]
          exact ih (unread word) (unread_lt (Nat.pos_of_ne_zero zero)) _

/-- A complete plan consumes its ordinary stack and its one framed bottom.
The bottom is then in C, while the unframed run has exposed the default zero. -/
theorem plan_exhausts (s : State) (bottom word : Nat) :
    run rows imp (appendStack s [bottom]) (plan gain s.stack.length word).word =
      {run rows imp s (plan gain s.stack.length word).word with stack := [], cache := bottom} ∧
    (run rows imp s (plan gain s.stack.length word).word).stack = [] ∧
    (run rows imp s (plan gain s.stack.length word).word).cache = 0 := by
  induction word using Nat.strongRecOn generalizing s with
  | ind word ih =>
      by_cases zero : word = 0
      · subst word
        rw [plan_zero]
        have ordinary := run_pops_append rows imp s []
        simp only [appendStack_nil] at ordinary
        rw [run_pops_append, ordinary]
        exact ⟨rfl, rfl, rfl⟩
      · rw [plan_nonzero gain s.stack.length zero]
        by_cases stop : (decodeCommand word).stops s.stack.length = true
        · simp only [stop, ite_true, run]
          cases command : decodeCommand word with
          | emit immediate rank => simp [command, Command.stops] at stop
          | pop immediate =>
              have empty : s.stack = [] := List.length_eq_zero_iff.mp (by simpa [command, Command.stops] using stop)
              simp [step, feed, appendStack, empty]
          | compare immediate =>
              have empty : s.stack = [] := List.length_eq_zero_iff.mp (by simpa [command, Command.stops] using stop)
              simp [step, feed, appendStack, empty]
        · have continues : (decodeCommand word).stops s.stack.length = false := Bool.eq_false_iff.mpr stop
          simp only [continues, Bool.false_eq_true, ite_false, run]
          rw [appendStack_step rows imp s [bottom] _ continues, ← length_step s (decodeCommand word)]
          exact ih (unread word) (unread_lt (Nat.pos_of_ne_zero zero)) _

end OpenTuring.Search.ProofCommands
