module
public import I0_387.UnaryTape

/-! Reflected ZF192 register macros. The short paths between the scans
touch a fixed number of cells. The scans and suffix copies are inductive. -/
@[expose] public section
namespace I0_387.Unary
open OpenTuring.Machine.Offset

/-- The nearest selector level is first. Level zero is the arithmetic operation. -/
def incChain : List Nat := [93,71,48,67,78,73,99,84,63,39,51]
def decChain : List Nat := [96,77,56,40,29,16,62,52,72,49,54]

def Selector (c : List Nat) :=
  ∀ i : Fin 10,
    Goes (c.getD (i.val+1) 0) false false true (c.getD i.val 0) ∧
    Goes (c.getD (i.val+1) 0) true true true (c.getD (i.val+1) 0)

theorem inc_rows : Selector incChain := by unfold Selector Goes; decide +kernel
theorem dec_rows : Selector decChain := by unfold Selector Goes; decide +kernel

private theorem selectBlocks {c : List Nat} (hc : Selector c) (pre : List Nat)
    (k : Nat) (bound : k + pre.length ≤ 10) (a p : Nat) :
    Runs (away (c.getD (k+pre.length) 0) (file pre a) p)
      (away (c.getD k 0) a (crossedFile pre p)) := by
  induction pre generalizing p with
  | nil => exact Runs.refl _
  | cons v vs ih =>
    let i := k + vs.length
    have hi : i < 10 := by simp only [List.length_cons] at bound; dsimp [i]; omega
    have rows := hc ⟨i, hi⟩
    change Runs (away (c.getD (i+1) 0) (ones (v+1) (z (file vs a))) p) _
    exact (scan_away rows.2 _ _ _).trans ((outward rows.1 _ _).trans (ih (by omega) _))

private theorem selectRegister {c : List Nat} (hc : Selector c) (pre : List Nat)
    (bound : pre.length + 2 ≤ 10) (a p : Nat) :
    Runs (away (c.getD (pre.length+2) 0) (z (z (file pre a))) p)
      (away (c.getD 0 0) a (crossedFile pre (z (z p)))) := by
  have h := selectBlocks hc pre 0 (by omega) a (z (z p))
  rw [Nat.zero_add] at h
  exact (outward (hc ⟨pre.length+1, by omega⟩).1 _ _).trans
    ((outward (hc ⟨pre.length, by omega⟩).1 _ _).trans h)

/-- Each local move lemma is used by the fixed-size path replays below. -/
private theorem dest (w d : Bool) (t : Nat) : push w (push d t) / 4 = t := by
  rw [show 4 = 2*2 by decide, ← Nat.div_div_eq_div_mul, pop_push, pop_push]

@[local simp] private theorem rows93 (b : Bool) : row offsetMachine 93 b =
    if b then push true (push true 93) + 1 else push true (push true 108) + 1 := by cases b <;> decide +kernel
@[local simp] private theorem rows108 (b : Bool) : row offsetMachine 108 b =
    if b then push false (push true 93) + 1 else push true (push false 110) + 1 := by cases b <;> decide +kernel
@[local simp] private theorem rows96 (b : Bool) : row offsetMachine 96 b =
    if b then push true (push true 110) + 1 else push false (push false 109) + 1 := by cases b <;> decide +kernel
@[local simp] private theorem rows110 (b : Bool) : row offsetMachine 110 b =
    if b then push false (push false 126) + 1 else push false (push false 125) + 1 := by cases b <;> decide +kernel
@[local simp] private theorem rows126 (b : Bool) : row offsetMachine 126 b =
    if b then push true (push true 126) + 1 else push false (push false 138) + 1 := by cases b <;> decide +kernel
@[local simp] private theorem rows125 (b : Bool) : row offsetMachine 125 b =
    if b then push true (push false 125) + 1 else push false (push false 96) + 1 := by cases b <;> decide +kernel
@[local simp] private theorem rows138 (b : Bool) : row offsetMachine 138 b =
    if b then push true (push true 108) + 1 else push true (push false 147) + 1 := by cases b <;> decide +kernel

local macro "replay" n:num : tactic => `(tactic|
  (refine ⟨$n, ?_⟩; simp [OpenTuring.PartialRun.advance, step, away, back, move, dest]))

private theorem markerOne (a p : Nat) :
    Runs (back 126 (z a) (o p)) (back 126 (z (o a)) p) := by replay 5

private theorem separator (a p : Nat) :
    Runs (back 126 (z a) (z (o p))) (back 126 (z (o (z a))) p) := by replay 4

private theorem gate (a p : Nat) :
    Runs (back 126 (z a) (z (z (o p)))) (back 147 (o (z (z a))) (o p)) := by replay 2

private theorem bubble (n a p : Nat) :
    Runs (back 126 (z a) (ones n p)) (back 126 (z (ones n a)) p) := by
  induction n generalizing a with
  | zero => exact Runs.refl _
  | succ n ih => exact (markerOne a _).trans (ones_slide n a ▸ ih (o a))

private theorem bubbleBlock (v a p : Nat) :
    Runs (back 126 (z a) (crossed v p)) (back 126 (z (block v a)) p) := by
  refine (separator a _).trans ?_
  simpa only [ones_slide, block] using bubble v (o (z a)) p

private theorem bubbleFile (vs : List Nat) (a p : Nat) :
    Runs (back 126 (z a) (crossedFile vs p)) (back 126 (z (file vs a)) p) := by
  induction vs generalizing p with
  | nil => exact Runs.refl _
  | cons v vs ih => exact (ih (crossed v p)).trans (bubbleBlock v (file vs a) p)

private theorem copyBlock (v a p : Nat) :
    Runs (away 93 (block v a) p) (away 108 a (o (ones (v+1) p))) :=
  (scan_away (q := 93) (by unfold Goes; decide +kernel) (v+1) (z a) p).trans
    (outward (q := 93) (t := 108) (b := false) (w := true)
      (by unfold Goes; decide +kernel) a _)

/-- Copy the finite suffix, turn in its blank exterior, then carry a hole back. -/
private theorem copySuffix (vs : List Nat) (p : Nat) :
    Runs (away 108 (file vs 0) (o p)) (back 126 (z (o (z (file vs 0)))) p) := by
  induction vs generalizing p with
  | nil =>
    change Runs (away 108 (z 0) (o p)) (back 126 (z (o (z 0))) p)
    replay 2
    rfl
  | cons v vs ih =>
    let a := file vs 0
    have enter : Runs (away 108 (o (ones v (z a))) (o p))
        (away 93 (ones v (z a)) (z (o p))) := by replay 1
    have carry := outward (q := 93) (t := 108) (b := false) (w := true)
      (by unfold Goes; decide +kernel) a (ones v (z (o p)))
    refine enter.trans ((scan_away (q := 93) (by unfold Goes; decide +kernel)
      v _ _).trans (carry.trans ((ih _).trans ((bubble v (o (z a)) _).trans ?_))))
    rw [ones_slide]
    exact separator (block v a) p

private theorem zeroGate (a p : Nat) :
    Runs (back 125 a (z (z p))) (back 109 (z (z a)) p) := by replay 2

private theorem zeroBlock (v a p : Nat) :
    Runs (back 125 a (crossed v p)) (back 125 (block v a) p) := by
  have sep : Runs (back 125 a (z (o (ones v p)))) (back 125 (z a) (o (ones v p))) := by replay 3
  exact sep.trans (scan_back (q := 125) (by unfold Goes; decide +kernel) (v+1) (z a) p)

private theorem zeroFile (vs : List Nat) (a p : Nat) :
    Runs (back 125 a (crossedFile vs p)) (back 125 (file vs a) p) := by
  induction vs generalizing p with
  | nil => exact Runs.refl _
  | cons v vs ih => exact (ih (crossed v p)).trans (zeroBlock v (file vs a) p)

/-- The success reader returns one cell farther out. Values before and after
the selected block are arbitrary, including any finite inactive register suffix. -/
theorem increment (pre post : List Nat) (bound : pre.length + 2 ≤ 10) (v p : Nat) :
    Runs (away (incChain.getD (pre.length+2) 0) (z (z (file (pre ++ v :: post) 0))) (o p))
      (back 147 (o (z (z (file (pre ++ (v+1) :: post) 0)))) (o p)) := by
  rw [file_append, file_append]
  let a := file post 0
  let tail := z (z (o p))
  refine (selectRegister inc_rows pre bound (block v a) (o p)).trans
    ((copyBlock v a _).trans ((copySuffix post _).trans ((bubble (v+1) (o (z a)) _).trans ?_)))
  rw [ones_slide]
  exact (bubbleFile pre (block (v+1) a) tail).trans (gate _ p)

/-- A zero test returns through state 109 and leaves the file and gate intact. -/
theorem decrementZero (pre post : List Nat) (bound : pre.length + 2 ≤ 10) (p : Nat) :
    Runs (away (decChain.getD (pre.length+2) 0) (z (z (file (pre ++ 0 :: post) 0))) p)
      (back 109 (z (z (file (pre ++ 0 :: post) 0))) p) := by
  rw [file_append]
  let a := file post 0
  have start (y : Nat) : Runs (away 96 (o (z a)) y) (back 125 (o (z a)) y) := by replay 3
  exact (selectRegister dec_rows pre bound (block 0 a) p).trans
    ((start _).trans ((zeroFile pre (block 0 a) _).trans (zeroGate _ p)))

/-- A nonzero block loses exactly one unary cell. -/
theorem decrementPositive (pre post : List Nat) (bound : pre.length + 2 ≤ 10) (v p : Nat) :
    Runs (away (decChain.getD (pre.length+2) 0) (z (z (file (pre ++ (v+1) :: post) 0))) (o p))
      (back 147 (o (z (z (file (pre ++ v :: post) 0)))) (o p)) := by
  rw [file_append, file_append]
  let a := file post 0
  have start (t y : Nat) : Runs (away 96 (o (o t)) y) (back 126 (z (o t)) y) := by replay 7
  exact (selectRegister dec_rows pre bound (block (v+1) a) (o p)).trans
    ((start _ _).trans ((bubbleFile pre (block v a) _).trans (gate _ p)))

end I0_387.Unary
