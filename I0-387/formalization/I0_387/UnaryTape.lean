module
public import OpenTuring.Machine.Offset.Window
public import I0_387.Machine

/-! The file grows to the right. The two views put the head on opposite
sides of the same cut. In both, the first stack points toward the file,
the second toward the decoder. This convention is the reflection of
ZF192's register proof. -/
@[expose] public section
namespace I0_387.Unary
open OpenTuring.Machine.Offset

abbrev z := push false
abbrev o := push true

def away (q file program : Nat) : Config := ⟨q, program, file⟩
def back (q file program : Nat) : Config :=
  ⟨q, program / 2, push (bit program) file⟩

theorem back_push (q : Nat) (b : Bool) (a p : Nat) :
    back q a (push b p) = away q (push b a) p := by simp [back, away]

def Runs (c d : Config) := ∃ n, OpenTuring.PartialRun.advance (OpenTuring.Machine.Offset.step offsetMachine) c n = some d

theorem Runs.refl (c : Config) : Runs c c := ⟨0, rfl⟩
theorem Runs.trans {a b c : Config} (h : Runs a b) (g : Runs b c) : Runs a c := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := g
  exact ⟨n+m, OpenTuring.PartialRun.advance_join hn hm⟩

def Goes (q : Nat) (b w right : Bool) (t : Nat) :=
  row offsetMachine q b = push w (push right t) + 1

theorem outward {q t : Nat} {b w : Bool} (h : Goes q b w true t) (a p : Nat) :
    Runs (away q (push b a) p) (away t a (push w p)) := by
  refine ⟨1, ?_⟩
  unfold Goes at h
  simp only [OpenTuring.PartialRun.advance, step, away, bit_push, h, Option.bind_some, move, pop_push]
  simp
  rw [show 4 = 2*2 by decide, ← Nat.div_div_eq_div_mul, pop_push, pop_push]

theorem inward {q t : Nat} {b w : Bool} (h : Goes q b w false t) (a p : Nat) :
    Runs (back q a (push b p)) (back t (push w a) p) := by
  refine ⟨1, ?_⟩
  unfold Goes at h
  rw [back_push]
  simp only [OpenTuring.PartialRun.advance, step, away, back, bit_push, h, Option.bind_some, move, pop_push]
  simp
  rw [show 4 = 2*2 by decide, ← Nat.div_div_eq_div_mul, pop_push, pop_push]

/-- An arbitrary run of ones stored on either side of the cut. -/
def ones : Nat → Nat → Nat
  | 0, t => t
  | n+1, t => o (ones n t)

theorem ones_slide (n t : Nat) : ones n (o t) = ones (n+1) t := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg o ih

theorem scan_away {q : Nat} (h : Goes q true true true q) (n a p : Nat) :
    Runs (away q (ones n a) p) (away q a (ones n p)) := by
  induction n generalizing p with
  | zero => exact Runs.refl _
  | succ n ih => exact (outward h _ _).trans (ones_slide n p ▸ ih (o p))

theorem scan_back {q : Nat} (h : Goes q true true false q) (n a p : Nat) :
    Runs (back q a (ones n p)) (back q (ones n a) p) := by
  induction n generalizing a with
  | zero => exact Runs.refl _
  | succ n ih => exact (inward h _ _).trans (ones_slide n a ▸ ih (o a))

def block (v t : Nat) := ones (v+1) (z t)
def crossed (v p : Nat) := z (ones (v+1) p)
def file (vs : List Nat) (t : Nat) := vs.foldr block t
def crossedFile (vs : List Nat) (p : Nat) := vs.foldl (fun tail v => crossed v tail) p

theorem file_append (xs ys : List Nat) (t : Nat) :
    file (xs ++ ys) t = file xs (file ys t) := by simp [file, List.foldr_append]

end I0_387.Unary
