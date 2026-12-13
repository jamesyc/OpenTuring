/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OpenTuring.Machine.Binary.Terminal.Execution
public import OpenTuring.Machine.Binary

@[expose] public section
namespace OpenTuring.Machine.Binary.Terminal

def trimFalse : List Bool → List Bool
  | [] => []
  | b :: bs =>
    match trimFalse bs with
    | [] => if b then [true] else []
    | rest => b :: rest

private theorem list_headD_eq_getD_zero (l : List Bool) (d : Bool) :
    l.headD d = l.getD 0 d := by
  cases l <;> rfl

private theorem list_tail_getD (l : List Bool) (k : ℕ) (d : Bool) :
    l.tail.getD k d = l.getD (k + 1) d := by
  cases l <;> simp

theorem getD_trimFalse (l : List Bool) (k : ℕ) :
    (trimFalse l).getD k false = l.getD k false := by
  induction l generalizing k with
  | nil => rfl
  | cons b bs ih =>
    unfold trimFalse
    split
    · next h =>
      have hbs : ∀ n, bs.getD n false = false := fun n => by
        rw [← ih n, h]; rfl
      cases k with
      | zero => cases b <;> rfl
      | succ k' =>
        cases b
        · exact (hbs k').symm
        · exact (hbs k').symm
    · next rest h =>
      cases k with
      | zero => rfl
      | succ k' => simpa [h] using ih k'

theorem trimFalse_eq_nil_iff (l : List Bool) :
    trimFalse l = [] ↔ ∀ k : ℕ, l.getD k false = false := by
  constructor
  · intro h k
    rw [← getD_trimFalse, h]
    rfl
  · intro h
    induction l with
    | nil => rfl
    | cons b bs ih =>
      have hb : b = false := by simpa using h 0
      have hbs : trimFalse bs = [] := ih (fun k => by simpa using h (k + 1))
      subst hb
      simp [trimFalse, hbs]

theorem trimFalse_eq_of_getD_eq {l₁ l₂ : List Bool}
    (h : ∀ k : ℕ, l₁.getD k false = l₂.getD k false) :
    trimFalse l₁ = trimFalse l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    symm
    exact (trimFalse_eq_nil_iff l₂).mpr (fun k => (h k).symm)
  | cons b₁ bs₁ ih =>
    cases l₂ with
    | nil =>
      exact (trimFalse_eq_nil_iff (b₁ :: bs₁)).mpr h
    | cons b₂ bs₂ =>
      have hb : b₁ = b₂ := by simpa using h 0
      have hbs : trimFalse bs₁ = trimFalse bs₂ := ih (fun k => by simpa using h (k + 1))
      subst hb
      simp [trimFalse, hbs]

@[simp] theorem trimFalse_idem (l : List Bool) : trimFalse (trimFalse l) = trimFalse l :=
  trimFalse_eq_of_getD_eq (getD_trimFalse l)

theorem getD_append_replicate_false (l : List Bool) (n k : ℕ) :
    (l ++ List.replicate n false).getD k false = l.getD k false := by
  induction l generalizing k with
  | nil =>
    rw [List.nil_append]
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      cases k with
      | zero => rfl
      | succ k' => simpa [List.replicate_succ] using ih k'
  | cons b bs ih =>
    cases k with
    | zero => rfl
    | succ k' => simpa using ih k'

/-- Zipper representation of a finitely-supported bi-infinite binary tape centered at the head.
- `left`: cells strictly left of the head, nearest-first (`left[k]` is at `head - (k + 1)`).
- `cur`: symbol at the head (`head`).
- `right`: cells strictly right of the head, nearest-first (`right[k]` is at `head + (k + 1)`).
Cells past the end of `left` or `right` are implicitly `false` (blank). -/
@[ext] structure Zipper : Type where
  left : List Bool
  cur : Bool
  right : List Bool
  deriving DecidableEq, Repr, Inhabited

namespace Zipper

/-- All-blank zipper tape. -/
def blank : Zipper := ⟨[], false, []⟩

/-- Overwrite the current head cell. -/
@[simp] def write (z : Zipper) (b : Bool) : Zipper :=
  { z with cur := b }

/-- Move the head one cell left (zero case-splits for symbolic proofs). -/
@[simp] def moveLeft (z : Zipper) : Zipper :=
  ⟨z.left.tail, z.left.headD false, z.cur :: z.right⟩

/-- Move the head one cell right (zero case-splits for symbolic proofs). -/
@[simp] def moveRight (z : Zipper) : Zipper :=
  ⟨z.cur :: z.left, z.right.headD false, z.right.tail⟩

/-- Move the head one cell in direction `d`. -/
@[simp] def move (z : Zipper) : Direction → Zipper
  | .left => z.moveLeft
  | .right => z.moveRight

/-- Write `b` and move in direction `d`. -/
@[simp] def step (z : Zipper) (b : Bool) (d : Direction) : Zipper :=
  (z.write b).move d

/-- Strip trailing blank (`false`) cells from both sides of the zipper. -/
def trim (z : Zipper) : Zipper :=
  ⟨trimFalse z.left, z.cur, trimFalse z.right⟩

@[simp] theorem trim_idem (z : Zipper) : z.trim.trim = z.trim := by
  simp [trim]

/-- Interpret a zipper centered at `head` as a canonical bi-infinite `Tape` (`ℤ → Bool`). -/
def toTape (z : Zipper) (head : ℤ) : Tape := fun i =>
  if i = head then z.cur
  else if head < i then z.right.getD (i - head - 1).toNat false
  else z.left.getD (head - i - 1).toNat false

@[simp] theorem toTape_self (z : Zipper) (head : ℤ) : z.toTape head head = z.cur := by
  simp [toTape]

theorem toTape_right (z : Zipper) (head : ℤ) (k : ℕ) :
    z.toTape head (head + (k + 1 : ℕ)) = z.right.getD k false := by
  have h1 : head + (k + 1 : ℕ) ≠ head := by omega
  have h2 : head < head + (k + 1 : ℕ) := by omega
  have h3 : (head + (k + 1 : ℕ) - head - 1).toNat = k := by omega
  simp only [toTape, h1, h2, h3, ↓reduceIte]

theorem toTape_left (z : Zipper) (head : ℤ) (k : ℕ) :
    z.toTape head (head - (k + 1 : ℕ)) = z.left.getD k false := by
  have h1 : head - (k + 1 : ℕ) ≠ head := by omega
  have h2 : ¬ head < head - (k + 1 : ℕ) := by omega
  have h3 : (head - (head - (k + 1 : ℕ)) - 1).toNat = k := by omega
  simp only [toTape, h1, h2, h3, ↓reduceIte]

@[simp] theorem toTape_blank (head : ℤ) : blank.toTape head = Tape.blank := by
  funext i
  unfold blank toTape Tape.blank
  by_cases h1 : i = head
  · simp [h1]
  · by_cases h2 : head < i <;> simp [h1, h2]

theorem toTape_write (z : Zipper) (head : ℤ) (b : Bool) :
    (z.write b).toTape head = Tape.write (z.toTape head) head b := by
  funext i
  by_cases h : i = head
  · subst h; simp [toTape, Tape.write]
  · simp [toTape, Tape.write, h]

theorem toTape_moveRight (z : Zipper) (head : ℤ) :
    z.moveRight.toTape (head + 1) = z.toTape head := by
  funext i
  by_cases h1 : i = head + 1
  · rw [h1]
    have hne : head + 1 ≠ head := by omega
    have hlt : head < head + 1 := by omega
    have h0 : (head + 1 - head - 1).toNat = 0 := by omega
    simp only [toTape, moveRight, hne, hlt, h0, ↓reduceIte, list_headD_eq_getD_zero]
  · by_cases h2 : head + 1 < i
    · have hne : i ≠ head := by omega
      have hlt : head < i := by omega
      have hidx : (i - head - 1).toNat = (i - (head + 1) - 1).toNat + 1 := by omega
      simp only [toTape, moveRight, h1, h2, hne, hlt, hidx, ↓reduceIte, list_tail_getD]
    · by_cases h3 : i = head
      · rw [h3]
        have h1' : head ≠ head + 1 := by omega
        have h2' : ¬ head + 1 < head := by omega
        have h0 : (head + 1 - head - 1).toNat = 0 := by omega
        simp only [toTape, moveRight, h1', h2', h0, ↓reduceIte]
        rfl
      · have hnotlt : ¬ head < i := by omega
        have hidx : (head + 1 - i - 1).toNat = (head - i - 1).toNat + 1 := by omega
        simp only [toTape, moveRight, h1, h2, h3, hnotlt, hidx, ↓reduceIte]
        rfl

theorem toTape_moveLeft (z : Zipper) (head : ℤ) :
    z.moveLeft.toTape (head - 1) = z.toTape head := by
  funext i
  by_cases h1 : i = head - 1
  · rw [h1]
    have hne : head - 1 ≠ head := by omega
    have hnotlt : ¬ head < head - 1 := by omega
    have h0 : (head - (head - 1) - 1).toNat = 0 := by omega
    simp only [toTape, moveLeft, hne, hnotlt, h0, ↓reduceIte, list_headD_eq_getD_zero]
  · by_cases h2 : head - 1 < i
    · by_cases h3 : i = head
      · rw [h3]
        have h1' : head ≠ head - 1 := by omega
        have h2' : head - 1 < head := by omega
        have h0 : (head - (head - 1) - 1).toNat = 0 := by omega
        simp only [toTape, moveLeft, h1', h2', h0, ↓reduceIte]
        rfl
      · have hlt : head < i := by omega
        have hidx : (i - (head - 1) - 1).toNat = (i - head - 1).toNat + 1 := by omega
        simp only [toTape, moveLeft, h1, h2, h3, hlt, hidx, ↓reduceIte]
        rfl
    · have hne : i ≠ head := by omega
      have hnotlt : ¬ head < i := by omega
      have hidx : (head - i - 1).toNat = (head - 1 - i - 1).toNat + 1 := by omega
      simp only [toTape, moveLeft, h1, h2, hne, hnotlt, hidx, ↓reduceIte, list_tail_getD]

theorem toTape_move (z : Zipper) (head : ℤ) (d : Direction) :
    (z.move d).toTape (head + displacement d) = z.toTape head := by
  cases d with
  | left => simpa [displacement, Int.sub_eq_add_neg] using toTape_moveLeft z head
  | right => simpa [displacement] using toTape_moveRight z head

theorem toTape_step (z : Zipper) (head : ℤ) (b : Bool) (d : Direction) :
    (z.step b d).toTape (head + displacement d) = Tape.write (z.toTape head) head b := by
  rw [step, toTape_move, toTape_write]

@[simp] theorem toTape_trim (z : Zipper) (head : ℤ) :
    z.trim.toTape head = z.toTape head := by
  funext i
  unfold trim toTape
  by_cases h1 : i = head
  · simp only [h1, ↓reduceIte]
  · by_cases h2 : head < i
    · simp only [h1, h2, ↓reduceIte, getD_trimFalse]
    · simp only [h1, h2, ↓reduceIte, getD_trimFalse]

/-- Exact decidable characterization of canonical tape equality for zippers:
two zippers centered at the same `head` denote the exact same `ℤ → Bool` tape iff
their trimmed forms are equal. -/
theorem toTape_eq_iff (z₁ z₂ : Zipper) (head : ℤ) :
    z₁.toTape head = z₂.toTape head ↔ z₁.trim = z₂.trim := by
  constructor
  · intro h
    refine Zipper.ext ?_ ?_ ?_
    · apply trimFalse_eq_of_getD_eq
      intro k
      have hk := congrFun h (head - (k + 1 : ℕ))
      rw [toTape_left, toTape_left] at hk
      exact hk
    · have h0 := congrFun h head
      rw [toTape_self, toTape_self] at h0
      exact h0
    · apply trimFalse_eq_of_getD_eq
      intro k
      have hk := congrFun h (head + (k + 1 : ℕ))
      rw [toTape_right, toTape_right] at hk
      exact hk
  · intro h
    rw [← toTape_trim z₁, ← toTape_trim z₂, h]

theorem toTape_append_replicate_false (L R : List Bool) (c : Bool) (m n : ℕ) (head : ℤ) :
    (⟨L ++ List.replicate m false, c, R ++ List.replicate n false⟩ : Zipper).toTape head =
      (⟨L, c, R⟩ : Zipper).toTape head := by
  rw [toTape_eq_iff]
  exact Zipper.ext
    (trimFalse_eq_of_getD_eq (getD_append_replicate_false L m))
    rfl
    (trimFalse_eq_of_getD_eq (getD_append_replicate_false R n))



/-- Place `xs` (left-to-right) starting at the head, followed immediately by `c :: R`. -/
def withRightPrefix (L : List Bool) : List Bool → Bool → List Bool → Zipper
  | [], c, R => ⟨L, c, R⟩
  | x :: xs, c, R => ⟨L, x, xs ++ c :: R⟩

/-- Place `xs` (right-to-left, nearest-to-head first) starting at the head, followed leftwards by `c
:: L`. -/
def withLeftPrefix (R : List Bool) : List Bool → Bool → List Bool → Zipper
  | [], c, L => ⟨L, c, R⟩
  | x :: xs, c, L => ⟨xs ++ c :: L, x, R⟩

@[simp] theorem withRightPrefix_nil (L : List Bool) (c : Bool) (R : List Bool) :
    withRightPrefix L [] c R = ⟨L, c, R⟩ := rfl

@[simp] theorem withRightPrefix_cons (L : List Bool) (x : Bool) (xs : List Bool)
    (c : Bool) (R : List Bool) :
    withRightPrefix L (x :: xs) c R = ⟨L, x, xs ++ c :: R⟩ := rfl

@[simp] theorem withLeftPrefix_nil (R : List Bool) (c : Bool) (L : List Bool) :
    withLeftPrefix R [] c L = ⟨L, c, R⟩ := rfl

@[simp] theorem withLeftPrefix_cons (R : List Bool) (x : Bool) (xs : List Bool)
    (c : Bool) (L : List Bool) :
    withLeftPrefix R (x :: xs) c L = ⟨xs ++ c :: L, x, R⟩ := rfl

end Zipper

/-- Zipper-backed configuration of an `N`-state, 2-symbol Turing machine. -/
@[ext] structure ZConfig (N : ℕ) : Type where
  state : Option (Fin N)
  head : ℤ
  tape : Zipper
  deriving DecidableEq, Repr

namespace ZConfig

/-- Predicate stating that a zipper configuration is halted. -/
def IsHalted {N : ℕ} (zc : ZConfig N) : Prop := zc.state = none

instance instDecidableIsHalted {N : ℕ} (zc : ZConfig N) : Decidable zc.IsHalted :=
  inferInstanceAs (Decidable (zc.state = none))

/-- Standard initial zipper configuration (state `0`, head `0`, all-blank tape). -/
def init {N : ℕ} [NeZero N] : ZConfig N :=
  ⟨some 0, 0, Zipper.blank⟩

/-- Convert a zipper configuration to its canonical `Config N`. -/
def toConfig {N : ℕ} (zc : ZConfig N) : Config N :=
  ⟨zc.state, zc.head, zc.tape.toTape zc.head⟩

/-- Canonicalize trailing blanks in the zipper tape. -/
def trim {N : ℕ} (zc : ZConfig N) : ZConfig N :=
  { zc with tape := zc.tape.trim }

@[simp] theorem init_toConfig {N : ℕ} [NeZero N] :
    (ZConfig.init (N := N)).toConfig = Config.init := by
  simp [ZConfig.init, Config.init, toConfig]

@[simp] theorem isHalted_toConfig {N : ℕ} (zc : ZConfig N) :
    zc.toConfig.IsHalted ↔ zc.IsHalted := Iff.rfl

@[simp] theorem toConfig_trim {N : ℕ} (zc : ZConfig N) :
    zc.trim.toConfig = zc.toConfig := by
  simp [trim, toConfig]

theorem toConfig_eq_iff {N : ℕ} (z₁ z₂ : ZConfig N) :
    z₁.toConfig = z₂.toConfig ↔ z₁.trim = z₂.trim := by
  constructor
  · intro h
    have hs : z₁.state = z₂.state := congrArg Config.state h
    have hh : z₁.head = z₂.head := congrArg Config.head h
    have ht : z₁.tape.toTape z₁.head = z₂.tape.toTape z₂.head := congrArg Config.tape h
    rw [hh] at ht
    exact ZConfig.ext hs hh ((Zipper.toTape_eq_iff z₁.tape z₂.tape z₂.head).mp ht)
  · intro h
    rw [← toConfig_trim z₁, ← toConfig_trim z₂, h]

end ZConfig

namespace TM

variable {N : ℕ}

/-- Single zipper step of `M` (O(1) list operations per step for fast kernel reduction). -/
def zstep (M : TM N) (zc : ZConfig N) : ZConfig N :=
  match zc.state with
  | none => zc
  | some q =>
    let t := M.trans q zc.tape.cur
    { state := t.next
      head := zc.head + displacement t.dir
      tape := zc.tape.step t.write t.dir }

/-- Execute `k` zipper steps of `M`. -/
def zsteps (M : TM N) : ℕ → ZConfig N → ZConfig N
  | 0, zc => zc
  | k + 1, zc => M.zsteps k (M.zstep zc)

@[simp] theorem zstep_halted (M : TM N) {zc : ZConfig N} (h : zc.IsHalted) :
    M.zstep zc = zc := by
  dsimp [ZConfig.IsHalted] at h
  simp [zstep, h]

@[simp] theorem zsteps_zero (M : TM N) (zc : ZConfig N) : M.zsteps 0 zc = zc := rfl

@[simp] theorem zsteps_one (M : TM N) (zc : ZConfig N) : M.zsteps 1 zc = M.zstep zc := rfl

theorem zsteps_succ (M : TM N) (k : ℕ) (zc : ZConfig N) :
    M.zsteps (k + 1) zc = M.zsteps k (M.zstep zc) := rfl

theorem zsteps_add (M : TM N) (a b : ℕ) (zc : ZConfig N) :
    M.zsteps (a + b) zc = M.zsteps b (M.zsteps a zc) := by
  induction a generalizing zc with
  | zero => simp
  | succ a ih => rw [Nat.succ_add, zsteps_succ, ih, zsteps_succ]

theorem zsteps_succ' (M : TM N) (k : ℕ) (zc : ZConfig N) :
    M.zsteps (k + 1) zc = M.zstep (M.zsteps k zc) := by
  rw [zsteps_add, zsteps_one]

@[simp] theorem zsteps_halted (M : TM N) {zc : ZConfig N} (h : zc.IsHalted) (k : ℕ) :
    M.zsteps k zc = zc := by
  induction k with
  | zero => rfl
  | succ k ih => rw [zsteps_succ, zstep_halted M h, ih]

/-- **Exact single-step bisimulation** between `zstep` and canonical `step`. -/
theorem zstep_toConfig (M : TM N) (zc : ZConfig N) :
    (M.zstep zc).toConfig = M.step zc.toConfig := by
  rcases zc with ⟨state, head, tape⟩
  cases state with
  | none => rfl
  | some q =>
    simp only [zstep, step, ZConfig.toConfig, Zipper.toTape_self]
    exact Config.ext rfl rfl (Zipper.toTape_step tape head _ _)

/-- **Exact multi-step bisimulation** between `zsteps` and canonical `steps`. -/
theorem zsteps_toConfig (M : TM N) (k : ℕ) (zc : ZConfig N) :
    (M.zsteps k zc).toConfig = M.steps k zc.toConfig := by
  induction k generalizing zc with
  | zero => rfl
  | succ k ih => rw [zsteps_succ, steps_succ, ih, zstep_toConfig]

theorem reaches_of_zsteps {M : TM N} {k : ℕ} {z₁ z₂ : ZConfig N}
    (h : M.zsteps k z₁ = z₂) : M.Reaches z₁.toConfig z₂.toConfig :=
  ⟨k, by rw [← zsteps_toConfig, h]⟩

theorem reaches_of_zsteps_trim {M : TM N} {k : ℕ} {z₁ z₂ : ZConfig N}
    (h : (M.zsteps k z₁).trim = z₂.trim) : M.Reaches z₁.toConfig z₂.toConfig :=
  ⟨k, by rw [← zsteps_toConfig, ZConfig.toConfig_eq_iff]; exact h⟩

theorem haltsFrom_toConfig_iff (M : TM N) (zc : ZConfig N) :
    M.HaltsFrom zc.toConfig ↔ ∃ k : ℕ, (M.zsteps k zc).IsHalted := by
  simp only [HaltsFrom, ← zsteps_toConfig, ZConfig.isHalted_toConfig]

theorem halts_iff_zsteps [NeZero N] (M : TM N) :
    M.Halts ↔ ∃ k : ℕ, (M.zsteps k ZConfig.init).IsHalted := by
  rw [Halts, ← ZConfig.init_toConfig, haltsFrom_toConfig_iff]

/-- Generalized right-scan loop on `ZConfig`: if in state `q`, every symbol `x ∈ xs`
writes `f x`, moves `R`, and stays in `q`, then scanning across `xs` (placed immediately
before `nextCur :: R`) takes `xs.length` steps, pushes `(xs.map f).reverse` onto `L`,
advances `head` by `xs.length`, and lands on `nextCur`. -/
theorem zsteps_scanRight (M : TM N) (q : Fin N) (f : Bool → Bool)
    (xs L R : List Bool) (nextCur : Bool) (head : ℤ)
    (hscan : ∀ x ∈ xs, M.trans q x = ⟨f x, .right, some q⟩) :
    M.zsteps xs.length ⟨some q, head, Zipper.withRightPrefix L xs nextCur R⟩ =
      ⟨some q, head + xs.length, ⟨(xs.map f).reverse ++ L, nextCur, R⟩⟩ := by
  induction xs generalizing L head with
  | nil => simp
  | cons x xs ih =>
    have hx : M.trans q x = ⟨f x, .right, some q⟩ := hscan x (by simp)
    have hxs : ∀ y ∈ xs, M.trans q y = ⟨f y, .right, some q⟩ :=
      fun y hy => hscan y (by simp [hy])
    have h1 :
        M.zstep ⟨some q, head, Zipper.withRightPrefix L (x :: xs) nextCur R⟩ =
          ⟨some q, head + 1, Zipper.withRightPrefix (f x :: L) xs nextCur R⟩ := by
      cases xs with
      | nil => simp [zstep, hx]
      | cons y ys => simp [zstep, hx]
    rw [List.length_cons, zsteps_succ, h1, ih (f x :: L) (head + 1) hxs]
    ext
    · rfl
    · dsimp; omega
    · simp [List.append_assoc]
    · rfl
    · rfl

/-- Constant-symbol right-scan loop across `n` copies of `b`, overwriting each with `b'`. -/
theorem zsteps_scanRight_replicate (M : TM N) (q : Fin N) (b b' : Bool)
    (n : ℕ) (L R : List Bool) (nextCur : Bool) (head : ℤ)
    (hscan : M.trans q b = ⟨b', .right, some q⟩) :
    M.zsteps n ⟨some q, head, Zipper.withRightPrefix L (List.replicate n b) nextCur R⟩ =
      ⟨some q, head + n, ⟨List.replicate n b' ++ L, nextCur, R⟩⟩ := by
  have h := zsteps_scanRight M q (fun _ => b') (List.replicate n b) L R nextCur head
    (fun x hx => by
      have hxb : x = b := List.eq_of_mem_replicate hx
      subst hxb; exact hscan)
  simpa [List.length_replicate, List.map_replicate, List.reverse_replicate] using h

/-- Generalized left-scan loop on `ZConfig`: if in state `q`, every symbol `x ∈ xs`
writes `f x`, moves `L`, and stays in `q`, then scanning left across `xs` (placed immediately
before `nextCur :: L`) takes `xs.length` steps, pushes `(xs.map f).reverse` onto `R`,
decrements `head` by `xs.length`, and lands on `nextCur`. -/
theorem zsteps_scanLeft (M : TM N) (q : Fin N) (f : Bool → Bool)
    (xs R L : List Bool) (nextCur : Bool) (head : ℤ)
    (hscan : ∀ x ∈ xs, M.trans q x = ⟨f x, .left, some q⟩) :
    M.zsteps xs.length ⟨some q, head, Zipper.withLeftPrefix R xs nextCur L⟩ =
      ⟨some q, head - xs.length, ⟨L, nextCur, (xs.map f).reverse ++ R⟩⟩ := by
  induction xs generalizing R head with
  | nil => simp
  | cons x xs ih =>
    have hx : M.trans q x = ⟨f x, .left, some q⟩ := hscan x (by simp)
    have hxs : ∀ y ∈ xs, M.trans q y = ⟨f y, .left, some q⟩ :=
      fun y hy => hscan y (by simp [hy])
    have h1 :
        M.zstep ⟨some q, head, Zipper.withLeftPrefix R (x :: xs) nextCur L⟩ =
          ⟨some q, head - 1, Zipper.withLeftPrefix (f x :: R) xs nextCur L⟩ := by
      cases xs with
      | nil => simp [zstep, hx, Int.sub_eq_add_neg]
      | cons y ys => simp [zstep, hx, Int.sub_eq_add_neg]
    rw [List.length_cons, zsteps_succ, h1, ih (f x :: R) (head - 1) hxs]
    ext
    · rfl
    · dsimp; omega
    · rfl
    · rfl
    · simp [List.append_assoc]

/-- Constant-symbol left-scan loop across `n` copies of `b`, overwriting each with `b'`. -/
theorem zsteps_scanLeft_replicate (M : TM N) (q : Fin N) (b b' : Bool)
    (n : ℕ) (R L : List Bool) (nextCur : Bool) (head : ℤ)
    (hscan : M.trans q b = ⟨b', .left, some q⟩) :
    M.zsteps n ⟨some q, head, Zipper.withLeftPrefix R (List.replicate n b) nextCur L⟩ =
      ⟨some q, head - n, ⟨L, nextCur, List.replicate n b' ++ R⟩⟩ := by
  have h := zsteps_scanLeft M q (fun _ => b') (List.replicate n b) R L nextCur head
    (fun x hx => by
      have hxb : x = b := List.eq_of_mem_replicate hx
      subst hxb; exact hscan)
  simpa [List.length_replicate, List.map_replicate, List.reverse_replicate] using h

end TM

end OpenTuring.Machine.Binary.Terminal
