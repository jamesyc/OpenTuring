module
public import OpenTuring.Machine.Tape.UnaryScan
@[expose] public section

namespace OpenTuring.Machine.Tape

open OpenTuring.Machine.Packed

variable {format : RowFormat}

inductive Atom
  | bit (b : Bool)
  | rep (i : Nat)
  deriving DecidableEq, Repr

def pack (v : Nat → Nat) : List Atom → Nat
  | [] => 0
  | .bit b :: xs => 2 * pack v xs + b.toNat
  | .rep i :: xs => ones (v i) (pack v xs)

/-- The head scans the first front cell; the rear starts on the opposite side. -/
structure WordConfig where
  q : Nat
  right : Bool
  rear : List Atom
  front : List Atom
  deriving DecidableEq, Repr

def WordConfig.decode (c : WordConfig) (v : Nat → Nat) : Configuration :=
  facing c.q c.right (pack v c.rear) (pack v c.front)

def Realizes (machine : Machine format) (a b : WordConfig) : Prop :=
  ∀ v, ∃ n, OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step machine) (a.decode v) n = some (b.decode v)

theorem Realizes.refl {machine : Machine format} (a : WordConfig) : Realizes machine a a := fun _ => ⟨0, rfl⟩

theorem Realizes.trans {machine : Machine format} {a b c : WordConfig} (h : Realizes machine a b) (k : Realizes machine b c) :
    Realizes machine a c := by
  intro v
  obtain ⟨n, hn⟩ := h v
  obtain ⟨m, hm⟩ := k v
  exact ⟨n+m, OpenTuring.PartialRun.advance_join hn hm⟩

/-- Pull the first available fixed mark past a string of symbolic unary blocks. -/
def takeOne : List Atom → Option (List Atom)
  | .bit true :: xs => some xs
  | .rep i :: xs => (takeOne xs).map (.rep i :: ·)
  | _ => none

/-- The word operations needed to move a fixed mark across symbolic blocks. -/
structure WordReading (A : Type u) where
  eval : List Atom → A
  push : Bool → A → A
  block : Nat → A → A
  eval_bit : ∀ b xs, eval (.bit b :: xs) = push b (eval xs)
  eval_block : ∀ i xs, eval (.rep i :: xs) = block i (eval xs)
  block_push : ∀ i tail, block i (push true tail) = push true (block i tail)
  blank_zero : push false (eval []) = eval []

theorem WordReading.takeOne_sound {A : Type u} (W : WordReading A) {xs ys}
    (h : takeOne xs = some ys) : W.eval xs = W.push true (W.eval ys) := by
  induction xs generalizing ys with
  | nil => simp [takeOne] at h
  | cons a xs ih =>
    cases a with
    | bit b =>
      cases b <;> simp [takeOne] at h
      subst ys
      exact W.eval_bit _ _
    | rep i =>
      cases e : takeOne xs with
      | none => simp [takeOne, e] at h
      | some t =>
        simp [takeOne, e] at h
        subst ys
        simp only [W.eval_block, ih e, W.block_push]

def packReading (v : Nat → Nat) : WordReading Nat where
  eval := pack v
  push b tail := 2 * tail + b.toNat
  block i := ones (v i)
  eval_bit _ _ := rfl
  eval_block _ _ := rfl
  block_push i tail := ones_push (v i) tail
  blank_zero := rfl

theorem takeOne_sound {xs ys} (h : takeOne xs = some ys) (v : Nat → Nat) :
    pack v xs = 2*pack v ys + 1 := (packReading v).takeOne_sound h

def moveBit (machine : Machine format) (q : Nat) (right : Bool) (rear : List Atom) (b : Bool)
    (rest : List Atom) : WordConfig :=
  let row := machine.table.lookup (2 * q + b.toNat)
  let written := Atom.bit (row / 2 % 2 == 1)
  let q' := row / 4
  let d := row % 2 == 1
  if d == right then ⟨q', d, written :: rear, rest⟩
  else ⟨q', d, written :: rest, rear⟩

private theorem bit_of_mod (n : Nat) : (n % 2 == 1).toNat = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

theorem moveBit_sound {machine : Machine format} {q : Nat} (bound : q < machine.workingStates)
    (dir : Bool) (rear : List Atom) (b : Bool) (rest : List Atom) (v : Nat → Nat) :
    step machine (facing q dir (pack v rear) (2*pack v rest + b.toNat)) =
      some ((moveBit machine q dir rear b rest).decode v) := by
  have valid : ¬machine.workingStates ≤ q := Nat.not_le.mpr bound
  cases b <;> cases dir <;>
    rcases Nat.mod_two_eq_zero_or_one (machine.table.lookup (2 * q)) with hdir | hdir
  all_goals rcases Nat.mod_two_eq_zero_or_one (machine.table.lookup (2 * q + 1)) with hdirOne | hdirOne
  all_goals
    simp [step, facing, moveBit, WordConfig.decode, pack, valid, hdir, hdirOne, bit_of_mod, Nat.add_mod] <;> omega


def symStep (machine : Machine format) (straightRows : List (Nat × Bool))
    (carryStates : List Nat) (c : WordConfig) : Option WordConfig :=
  match c.front with
  | [] => none
  | .bit b :: rest =>
    if c.q < machine.workingStates then some (moveBit machine c.q c.right c.rear b rest) else none
  | .rep i :: rest =>
    if (c.q,c.right) ∈ straightRows then some { c with rear := .rep i :: c.rear, front := rest }
    else if c.q ∈ carryStates ∧ c.right = false then
      match c.rear with
      | .bit false :: rear =>
        some { c with rear := .bit false :: .rep i :: rear, front := rest }
      | _ => none
    else if c.q < machine.workingStates then
      (takeOne rest).map (moveBit machine c.q c.right c.rear true <| .rep i :: ·)
    else none


/-- Interpret a successful symbolic step from the four ways it can advance. -/
theorem symStep_sound_cases {machine : Machine format} {straightRows : List (Nat × Bool)}
    {carryStates : List Nat} {relation : WordConfig → WordConfig → Prop}
    (single : ∀ {q} (dir : Bool) (rear : List Atom) (b : Bool) (rest : List Atom),
      q < machine.workingStates →
      relation ⟨q, dir, rear, .bit b :: rest⟩ (moveBit machine q dir rear b rest))
    (straight : ∀ {q dir} (rear rest : List Atom) (i : Nat),
      (q, dir) ∈ straightRows →
      relation ⟨q, dir, rear, .rep i :: rest⟩ ⟨q, dir, .rep i :: rear, rest⟩)
    (carry : ∀ {q} (rear rest : List Atom) (i : Nat),
      (q, false) ∉ straightRows → q ∈ carryStates →
      relation ⟨q, false, .bit false :: rear, .rep i :: rest⟩
        ⟨q, false, .bit false :: .rep i :: rear, rest⟩)
    (pull : ∀ {q} (dir : Bool) (rear : List Atom) (i : Nat) {rest tail : List Atom},
      (q, dir) ∉ straightRows → ¬(q ∈ carryStates ∧ dir = false) →
      q < machine.workingStates → takeOne rest = some tail →
      relation ⟨q, dir, rear, .rep i :: rest⟩ (moveBit machine q dir rear true (.rep i :: tail)))
    {c t} (ok : symStep machine straightRows carryStates c = some t) : relation c t := by
  rcases c with ⟨q, dir, rear, front⟩
  cases front with
  | nil => simp [symStep] at ok
  | cons a rest =>
    cases a with
    | bit b =>
      by_cases valid : q < machine.workingStates
      · simp [symStep, valid] at ok
        subst t
        exact single dir rear b rest valid
      · simp [symStep, valid] at ok
    | rep i =>
      by_cases listed : (q, dir) ∈ straightRows
      · simp [symStep, listed] at ok
        subst t
        exact straight rear rest i listed
      by_cases carries : q ∈ carryStates ∧ dir = false
      · obtain ⟨inCarry, rfl⟩ := carries
        cases rear with
        | nil => simp [symStep, listed, inCarry] at ok
        | cons a rear =>
          cases a with
          | rep => simp [symStep, listed, inCarry] at ok
          | bit b =>
            cases b with
            | true => simp [symStep, listed, inCarry] at ok
            | false =>
              simp [symStep, listed, inCarry] at ok
              subst t
              exact carry rear rest i listed inCarry
      by_cases valid : q < machine.workingStates
      · cases pulled : takeOne rest with
        | none => simp [symStep, listed, carries, valid, pulled] at ok
        | some tail =>
          simp [symStep, listed, carries, valid, pulled] at ok
          subst t
          exact pull dir rear i listed carries valid pulled
      · simp [symStep, listed, carries, valid] at ok

theorem symStep_sound_of {machine : Machine format} {straightRows : List (Nat × Bool)}
    {carryStates : List Nat} {relation : WordConfig → WordConfig → Prop}
    (single : ∀ {q} (dir : Bool) (rear : List Atom) (b : Bool) (rest : List Atom),
      q < machine.workingStates →
      relation ⟨q, dir, rear, .bit b :: rest⟩ (moveBit machine q dir rear b rest))
    (straight : ∀ {q dir} (rear rest : List Atom) (i : Nat),
      (q, dir) ∈ straightRows →
      relation ⟨q, dir, rear, .rep i :: rest⟩ ⟨q, dir, .rep i :: rear, rest⟩)
    (carry : ∀ {q} (rear rest : List Atom) (i : Nat),
      q ∈ carryStates → relation ⟨q, false, .bit false :: rear, .rep i :: rest⟩
        ⟨q, false, .bit false :: .rep i :: rear, rest⟩)
    (pull : ∀ {q} (dir : Bool) (rear : List Atom) (i : Nat) {rest tail : List Atom},
      q < machine.workingStates → takeOne rest = some tail →
      relation ⟨q, dir, rear, .rep i :: rest⟩ (moveBit machine q dir rear true (.rep i :: tail)))
    {c t} (ok : symStep machine straightRows carryStates c = some t) : relation c t :=
  symStep_sound_cases single straight (fun rear rest i _ => carry rear rest i)
    (fun {q} dir rear i {rest tail} _ _ => pull (q := q) dir rear i (rest := rest) (tail := tail)) ok

/-- Add arbitrary unread tape on both sides of a bounded symbolic window. -/
def extend (c : WordConfig) (l r : List Atom) : WordConfig :=
  if c.right then { c with rear := c.rear ++ l, front := c.front ++ r }
  else { c with rear := c.rear ++ r, front := c.front ++ l }

private theorem takeOne_append {xs ys : List Atom} (h : takeOne xs = some ys) (tail) :
    takeOne (xs ++ tail) = some (ys ++ tail) := by
  induction xs generalizing ys with
  | nil => simp [takeOne] at h
  | cons a xs ih =>
    cases a with
    | bit b => cases b <;> simp [takeOne] at h ⊢; exact h
    | rep i =>
      cases e : takeOne xs with
      | none => simp [takeOne,e] at h
      | some t => simp [takeOne,e] at h; subst ys; simp [takeOne,ih e]

theorem symStep_extend {machine : Machine format} {straightRows : List (Nat × Bool)}
    {carryStates : List Nat} {a b} (h : symStep machine straightRows carryStates a = some b) (l r) :
    symStep machine straightRows carryStates (extend a l r) = some (extend b l r) := by
  rcases a with ⟨q,d,back,front⟩
  cases front with
  | nil => simp [symStep] at h
  | cons a front =>
    cases a with
    | bit b =>
      by_cases hq : q < machine.workingStates
      · simp [symStep,hq] at h
        subst_vars
        cases d <;> simp [extend,symStep,hq,moveBit] <;> split <;> simp_all
      · simp [symStep,hq] at h
    | rep i =>
      by_cases straight : (q,d) ∈ straightRows
      · simp [symStep, straight] at h
        subst_vars
        cases d <;> simp_all [extend,symStep]
      by_cases car : q ∈ carryStates ∧ d = false
      · obtain ⟨listed, rfl⟩ := car
        cases back with
        | nil => simp [symStep, straight, listed] at h
        | cons a back =>
          cases a with
          | rep => simp [symStep, straight, listed] at h
          | bit v =>
            cases v <;> simp [symStep, straight, listed] at h
            subst_vars
            simp [extend, symStep, straight, listed]
      by_cases valid : q < machine.workingStates
      · cases hOne : takeOne front with
        | none => simp [symStep,straight,car,valid,hOne] at h
        | some t =>
          simp [symStep,straight,car,valid,hOne] at h
          subst_vars
          cases d <;> simp_all [extend,symStep,takeOne_append hOne,moveBit] <;> split <;> simp_all
      · simp [symStep,straight,car,valid] at h

end OpenTuring.Machine.Tape
