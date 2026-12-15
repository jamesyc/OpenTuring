module

public import OpenTuring.Search.ProofCommands
public import OpenTuring.Search.CantorEpochs

/-! Finite plans for Cantor-coded command words and an exhaustive epoch cursor.
The stack growth of an emit instruction is a parameter, so this construction
does not depend on a particular numerical calculus or number of axiom rows.
-/

@[expose] public section
namespace OpenTuring.Search.ProofCommands
open OpenTuring.Encoding.Pairing.Cantor

def Command.tag : Command → Nat
  | .pop _ => 0
  | .compare _ => 1
  | .emit _ rank => rank + 2

def Command.immediate : Command → Nat
  | .pop d | .compare d | .emit d _ => d

def Command.encode (command : Command) (tail : Nat) : Nat :=
  pair command.tag (pair command.immediate tail)

def encodeWord : Word → Nat → Nat
  | [], tail => tail
  | command :: word, tail => command.encode (encodeWord word tail)

def decodeCommand (n : Nat) : Command :=
  match unpairLeft n with
  | 0 => .pop (unpairLeft (unpairRight n))
  | 1 => .compare (unpairLeft (unpairRight n))
  | rank + 2 => .emit (unpairLeft (unpairRight n)) rank

def unread (n : Nat) : Nat := unpairRight (unpairRight n)

@[simp] theorem decode_encode (command : Command) (tail : Nat) :
    decodeCommand (command.encode tail) = command := by
  cases command <;> simp [Command.encode, Command.tag, Command.immediate, decodeCommand]

@[simp] theorem unread_encode (command : Command) (tail : Nat) :
    unread (command.encode tail) = tail := by
  simp [unread, Command.encode]

theorem unread_lt {n : Nat} (positive : 0 < n) : unread n < n := by
  have first := twice_unpairRight_le n
  have second := twice_unpairRight_le (unpairRight n)
  unfold unread
  omega

theorem unread_le (n : Nat) : unread n ≤ n := by
  have first := twice_unpairRight_le n
  have second := twice_unpairRight_le (unpairRight n)
  unfold unread
  omega

theorem encode_gt (command : Command) {tail : Nat} (positive : 0 < tail) :
    tail < command.encode tail := by
  have first := twice_right_le command.immediate tail
  have second := twice_right_le command.tag (pair command.immediate tail)
  unfold Command.encode
  omega

theorem encodeWord_length (word : Word) {tail : Nat} (positive : 0 < tail) :
    tail + word.length ≤ encodeWord word tail := by
  induction word with
  | nil => simp [encodeWord]
  | cons command word ih =>
    have step := encode_gt command (show 0 < encodeWord word tail by omega)
    simp only [encodeWord, List.length_cons]
    omega

def Command.nextLength (gain : Nat → Nat) (length : Nat) : Command → Nat
  | .pop _ | .compare _ => length - 1
  | .emit _ rank => length + gain rank

def Command.stops (length : Nat) : Command → Bool
  | .pop _ | .compare _ => length == 0
  | .emit _ _ => false

structure ExecutionPlan where
  word : Word
  remainder : Nat
  deriving Repr

def plan (gain : Nat → Nat) (length n : Nat) : ExecutionPlan :=
  if zero : n = 0 then ⟨pops (length + 1), 0⟩
  else
    let command := decodeCommand n
    if command.stops length then ⟨[command], unread n⟩
    else
      let rest := plan gain (command.nextLength gain length) (unread n)
      ⟨command :: rest.word, rest.remainder⟩
termination_by n
decreasing_by exact unread_lt (Nat.pos_of_ne_zero zero)

theorem plan_zero (gain : Nat → Nat) (length : Nat) :
    plan gain length 0 = ⟨pops (length + 1), 0⟩ := by rw [plan]; rfl

theorem plan_nonzero (gain : Nat → Nat) (length : Nat) {n : Nat} (nonzero : n ≠ 0) :
    plan gain length n =
      if (decodeCommand n).stops length then ⟨[decodeCommand n], unread n⟩
      else
        let rest := plan gain ((decodeCommand n).nextLength gain length) (unread n)
        ⟨decodeCommand n :: rest.word, rest.remainder⟩ := by
  rw [plan, dite_eq_right nonzero]

theorem remainder_le (gain : Nat → Nat) (length n : Nat) :
    (plan gain length n).remainder ≤ n := by
  induction n using Nat.strongRecOn generalizing length with
  | ind n ih =>
    by_cases zero : n = 0
    · subst n; rw [plan_zero]; exact Nat.zero_le _
    · rw [plan_nonzero gain length zero]
      split
      · exact unread_le n
      · exact Nat.le_trans (ih (unread n) (unread_lt (Nat.pos_of_ne_zero zero)) _)
          (unread_le n)

theorem remainder_le_unread (gain : Nat → Nat) (length n : Nat) :
    (plan gain length n).remainder ≤ unread n := by
  by_cases zero : n = 0
  · subst n; rw [plan_zero]; exact Nat.zero_le _
  · rw [plan_nonzero gain length zero]
    split
    · exact Nat.le_refl _
    · exact remainder_le gain _ _

theorem remainder_zero_of_length (gain : Nat → Nat) (length n : Nat) (enough : n ≤ length) :
    (plan gain length n).remainder = 0 := by
  induction n using Nat.strongRecOn generalizing length with
  | ind n ih =>
    by_cases zero : n = 0
    · subst n; rw [plan_zero]
    · have positive : 0 < length := by omega
      have tail := unread_lt (Nat.pos_of_ne_zero zero)
      have next : unread n ≤ (decodeCommand n).nextLength gain length := by
        cases decodeCommand n <;> simp only [Command.nextLength] <;> omega
      have continues : (decodeCommand n).stops length = false := by
        cases decodeCommand n <;> simp [Command.stops, show length ≠ 0 by omega]
      rw [plan_nonzero gain length zero, continues]
      exact ih (unread n) tail _ next

theorem remainder_zero_of_tag (gain : Nat → Nat) (growth : ∀ r, r + 1 ≤ gain r)
    (n : Nat) (large : unread n + 2 ≤ unpairLeft n) :
    (plan gain 0 n).remainder = 0 := by
  have nonzero : n ≠ 0 := by intro h; subst n; change 0 + 2 ≤ 0 at large; omega
  have tag : ∃ rank, unpairLeft n = rank + 2 := ⟨unpairLeft n - 2, by omega⟩
  obtain ⟨rank, tag⟩ := tag
  have command : decodeCommand n = .emit (unpairLeft (unpairRight n)) rank := by
    simp [decodeCommand, tag]
  rw [plan_nonzero gain 0 nonzero, command]
  change (plan gain (0 + gain rank) (unread n)).remainder = 0
  apply remainder_zero_of_length
  have hg := growth rank
  omega

theorem residual (gain : Nat → Nat) (growth : ∀ r, r + 1 ≤ gain r) :
    CantorEpochs.Residual (fun n => (plan gain 0 n).remainder) where
  bounded := remainder_le_unread gain 0
  exhausted := remainder_zero_of_tag gain growth

theorem plan_word_prefix (gain : Nat → Nat) (word : Word) (length tail : Nat)
    (positive : 0 < tail) (room : word.length ≤ length) :
    ∃ suffix, (plan gain length (encodeWord word tail)).word = word ++ suffix := by
  induction word generalizing length with
  | nil => exact ⟨(plan gain length tail).word, rfl⟩
  | cons command word ih =>
    have codePositive := encodeWord_length word positive
    have nonzero : command.encode (encodeWord word tail) ≠ 0 := by
      have h := encode_gt command (show 0 < encodeWord word tail by omega)
      omega
    have roomPositive : length ≠ 0 := by simp only [List.length_cons] at room; omega
    have continues : command.stops length = false := by
      cases command <;> simp [Command.stops, roomPositive]
    have next : word.length ≤ command.nextLength gain length := by
      cases command <;> simp only [Command.nextLength] <;> simp only [List.length_cons] at room <;> omega
    obtain ⟨suffix, suffix_eq⟩ := ih (command.nextLength gain length) next
    refine ⟨suffix, ?_⟩
    change (plan gain length (command.encode (encodeWord word tail))).word = _
    rw [plan_nonzero gain length nonzero, decode_encode, unread_encode, continues]
    change command :: (plan gain (command.nextLength gain length) (encodeWord word tail)).word = _
    rw [suffix_eq]; rfl

def epochWord (gain : Nat → Nat) (epoch : Nat) : Word :=
  (plan gain 0 (CantorEpochs.cursor (fun n => (plan gain 0 n).remainder) epoch)).word

/-- Every finite command word occurs in an epoch, after a single emit command.
The result identifies an actual epoch index; it is stronger than enumeration
by an externally chosen code. -/
theorem epoch_contains (gain : Nat → Nat) (growth : ∀ r, r + 1 ≤ gain r) (word : Word) :
    ∃ epoch rank suffix, epochWord gain epoch = .emit 0 rank :: (word ++ suffix) := by
  let k := encodeWord word 3
  have bound : 3 + word.length ≤ k := encodeWord_length word (by decide)
  have sync := (residual gain growth).synchronize (show 3 ≤ k by omega)
  let code := pair (k + 3) (pair 0 k)
  refine ⟨code - 2, k + 1, ?_⟩
  obtain ⟨suffix, contains⟩ := plan_word_prefix gain word (gain (k + 1)) 3 (by decide)
    (by have h := growth (k + 1); omega)
  refine ⟨suffix, ?_⟩
  unfold epochWord
  rw [sync]
  have code_nonzero : code ≠ 0 := by
    have h := positive_left (show 0 < k + 3 by omega) (pair 0 k)
    exact Nat.ne_of_gt h
  rw [plan_nonzero gain 0 code_nonzero]
  have command : decodeCommand code = .emit 0 (k + 1) := by
    simp only [code, decodeCommand, unpairLeft_pair, unpairRight_pair]
  have tail : unread code = k := by simp [unread, code]
  rw [command, tail]
  simp only [Command.stops, Bool.false_eq_true, ↓reduceIte, Command.nextLength, Nat.zero_add]
  change .emit 0 (k + 1) :: (plan gain (gain (k + 1)) k).word = _
  rw [contains]

theorem hit_frame (rows : Rows) (imp : Nat → Nat → Nat) {goal : Nat} (s : State)
    (before word after : Word) (hit : Hit rows imp goal (run rows imp s before) word) :
    Hit rows imp goal s (before ++ word ++ after) := by
  obtain ⟨front, suffix, immediate, eq, observes⟩ := hit
  refine ⟨before ++ front, suffix ++ after, immediate, ?_, ?_⟩
  · rw [eq]; simp only [List.append_assoc, List.cons_append]
  · rw [run_append]; exact observes

/-- Detection by a word from every state implies detection in an actual epoch,
again from every state. No safety hypothesis is needed for this direction. -/
theorem detects_in_epoch (rows : Rows) (imp : Nat → Nat → Nat)
    (gain : Nat → Nat) (growth : ∀ r, r + 1 ≤ gain r) {goal : Nat}
    (word : Word) (detects : ∀ s, Hit rows imp goal s word) :
    ∃ epoch, ∀ s, Hit rows imp goal s (epochWord gain epoch) := by
  obtain ⟨epoch, rank, suffix, eq⟩ := epoch_contains gain growth word
  refine ⟨epoch, ?_⟩
  intro s
  rw [eq]
  exact hit_frame rows imp s [.emit 0 rank] word suffix (detects _)

end OpenTuring.Search.ProofCommands
