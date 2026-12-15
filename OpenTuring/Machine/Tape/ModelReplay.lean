module
public import OpenTuring.Machine.Tape.SymbolicTrace
public import OpenTuring.Machine.Tape.ModelWords

@[expose] public section

namespace OpenTuring.Machine.Tape.Model

open OpenTuring.Machine.Packed OpenTuring.Arithmetic.Machine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {format : RowFormat} {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
noncomputable def pose (q : Nat) (d : Bool) (rear front : M) : M :=
  if d then encode (q : M) rear front else fromLeft q front rear

noncomputable def code (c : WordConfig) (v : Nat → M) : M :=
  pose c.q c.right (word v c.rear) (word v c.front)

theorem straight {machine : Machine format} {q : Nat} {dir : Bool}
    (active : q < machine.workingStates)
    (row : machine.table.lookup (2 * q + 1) = 4*q+2+dir.toNat)
    (n rear front : M) :
    Reaches machine (pose q dir rear (repeatBit true n front))
      (pose q dir (repeatBit true n rear) front) := by
  cases dir with
  | false =>
    exact ⟨n, scan_left (read := true) (write := true) active (by simpa using row) n front rear⟩
  | true =>
    exact ⟨n, scan_right (read := true) (write := true) active (by simpa using row) n rear front⟩

/-- Model induction lifts the leftward carry across a possibly nonstandard block. -/
theorem carry {machine : Machine format} {q : Nat}
    (carryOne : ∀ x y : M, Reaches machine (fromLeft q (pushBit true y) (pushBit false x))
      (fromLeft q y (pushBit false (pushBit true x))))
    (n x y : M) :
    Reaches machine (fromLeft q (repeatBit true n y) (pushBit false x))
      (fromLeft q y (pushBit false (repeatBit true n x))) := by
  let path (i : M) := fromLeft q (repeatBit true (n-i) y) (pushBit false (repeatBit true i x))
  have follows (i : M) : i ≤ n → Reaches machine (path 0) (path i) := by
    induction i using ISigma1.sigma1_succ_induction with
    | zero => exact fun _ => Reaches.refl _ _
    | succ i ih =>
      intro le
      have lt := succ_le_iff_lt.mp le
      have shift : n-i = (n-(i+1))+1 := by
        simpa only [zero_add,add_zero] using (sub_succ_add_succ lt (0 : M)).symm
      apply (ih (le_of_lt lt)).trans
      dsimp only [path]
      rw [shift, repeatBit_succ, repeatBit_succ]
      exact carryOne _ _
    | hP =>
      have h : 𝚺ᴬ₁-Relation (Reaches (M := M) machine) := Reaches.definable _
      dsimp only [path]
      unfold fromLeft pushBit encode divIn remIn
      definability
  simpa [path] using follows n (le_refl _)

/-- The existing finite symbolic verifier, interpreted on a model's own
natural numbers. Lengths and running times can be nonstandard. -/
def RealizesIn (machine : Machine format) (a b : WordConfig) : Prop :=
  ∀ v : Nat → M, Reaches machine (code a v) (code b v)

private theorem row_parts (n : Nat) :
    n = 4*(n/4) + 2*(n/2%2 == 1).toNat + (n%2 == 1).toNat := by
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;>
    rcases Nat.mod_two_eq_zero_or_one (n/2) with g|g <;>
    simp [h,g] <;> omega

private theorem single_bit {machine : Machine format} {q} (valid : q < machine.workingStates)
    (dir : Bool) (rear : List Atom) (b : Bool) (rest : List Atom) (v : Nat → M) :
    Reaches machine (pose q dir (word v rear) (pushBit b (word v rest)))
      (code (moveBit machine q dir rear b rest) v) := by
  let n := machine.table.lookup (2 * q + b.toNat)
  let w := n/2%2 == 1
  let d := n%2 == 1
  have row : machine.table.lookup (2 * q + b.toNat) = 4*(n/4) + 2*w.toNat + d.toNat := row_parts n
  change Reaches machine _ (code (if d == dir then ⟨n/4,d, .bit w :: rear, rest⟩
    else ⟨n/4,d,.bit w :: rest,rear⟩) v)
  cases dir <;> cases hd : d
  all_goals rw [hd] at row
  · apply Reaches.single
    simpa only [pose, code, word, fromLeft_pushBit, ↓reduceIte, Bool.false_eq_true, beq_self_eq_true]
      using Reaches.tick_of_row (dir := false) valid row (word v rest) (word v rear)
  · apply Reaches.single
    simpa only [pose, code, word, fromLeft_pushBit, ↓reduceIte, Bool.false_eq_true,
      show (true == false) = false from rfl, show (false == true) = false from rfl] using
      Reaches.tick_of_row (dir := true) valid row (word v rest) (word v rear)
  · apply Reaches.single
    simpa only [pose, code, word, fromLeft_pushBit, ↓reduceIte, Bool.false_eq_true,
      show (true == false) = false from rfl, show (false == true) = false from rfl] using
      Reaches.tick_of_row (dir := false) valid row (word v rear) (word v rest)
  · apply Reaches.single
    simpa only [pose, code, word, ↓reduceIte, Bool.false_eq_true, beq_self_eq_true] using
      Reaches.tick_of_row (dir := true) valid row (word v rear) (word v rest)

private noncomputable def wordReading (v : Nat → M) : WordReading M where
  eval := word v
  push := pushBit
  block i := repeatBit true (v i)
  eval_bit _ _ := rfl
  eval_block _ _ := rfl
  block_push i tail := repeatBit_push true (v i) tail
  blank_zero := pushBit_false_zero

private theorem take_one {xs ys} (h : takeOne xs = some ys) (v : Nat → M) :
    word v xs = pushBit true (word v ys) := (wordReading v).takeOne_sound h

theorem symbolic_step {machine : Machine format} {straightRows : List (Nat × Bool)} {carryStates : List Nat}
    (straightStep : ∀ {q dir}, (q, dir) ∈ straightRows → ∀ n rear front : M,
      Reaches machine (pose q dir rear (repeatBit true n front))
        (pose q dir (repeatBit true n rear) front))
    (carryStep : ∀ {q}, q ∈ carryStates → ∀ n x y : M,
      Reaches machine (fromLeft q (repeatBit true n y) (pushBit false x))
        (fromLeft q y (pushBit false (repeatBit true n x))))
    {c t} (ok : symStep machine straightRows carryStates c = some t) :
    RealizesIn (M := M) machine c t := by
  apply symStep_sound_cases (relation := RealizesIn (M := M) machine) _ _ _ _ ok
  · intro q dir rear b rest valid v
    exact single_bit valid dir rear b rest v
  · intro q dir rear rest i listed v
    exact straightStep listed (v i) (word v rear) (word v rest)
  · intro q rear rest i _ listed v
    exact carryStep listed (v i) (word v rear) (word v rest)
  · intro q dir rear i rest tail _ _ valid pulled v
    change Reaches machine (pose q dir _ (repeatBit true (v i) (word v rest))) _
    rw [take_one pulled, repeatBit_push]
    exact single_bit valid dir rear true (.rep i :: tail) v

private theorem norm_word (v : Nat → M) (xs) : word v (normalizeSide xs) = word v xs :=
  (wordReading v).normalizeSide_sound xs

private theorem pose_eq {x y} (ok : samePose x y = true) (v : Nat → M) : code x v = code y v := by
  simp only [samePose, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨qs, dirs⟩, rears⟩, fronts⟩ := ok
  simp only [code,qs,dirs,← norm_word v x.rear, ← norm_word v x.front,rears,fronts,norm_word]


/-- Interpret a finite symbolic trace over the model's natural numbers. -/
theorem trace_model {machine : Machine format} {stepConfig : WordConfig → Option WordConfig}
    (sound : ∀ {a b}, stepConfig a = some b → RealizesIn (M := M) machine a b)
    {a b} (path : Trace stepConfig a b) : RealizesIn (M := M) machine a b :=
  path.interpret (fun _ _ => Reaches.refl _ _) sound
    (fun eq v => by rw [pose_eq eq v]; exact Reaches.refl _ _)
    (fun x y v => (x v).trans (y v))

end OpenTuring.Machine.Tape.Model
