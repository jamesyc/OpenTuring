module
public import OpenTuring.Machine.Binary.Terminal.Window
@[expose] public section
namespace OpenTuring.RegisterMachine.UnaryController
open OpenTuring.Machine.Binary.Terminal OpenTuring.Machine.Binary.Terminal.Window

/-- A finite replay against the supplied physical controller and word layout.
The width indexes head locations; the state count is the halt sentinel. -/
structure Segment {N w : Nat} (machine : TM N) (cells : Nat → List Bool) where
  state : Fin N
  head : Fin w
  address : Nat
  duration : Nat
  target : Nat
  result : Nat

variable {N w : Nat} {machine : TM N} {cells : Nat → List Bool}

def Segment.left (s : Segment (w := w) machine cells) : List Bool :=
  ((true :: cells s.address).take (s.head.val + 1)).reverse

def Segment.right (s : Segment (w := w) machine cells) : List Bool :=
  (true :: cells s.address).drop (s.head.val + 1)

def atCap {N : Nat} (_ : Fin N) (left : List Bool) : Bool := left.isEmpty

def Segment.check (s : Segment (w := w) machine cells) : Bool :=
  if bound : s.target < N then
    decide (twRun1 machine atCap s.duration s.state s.left s.right =
      some (⟨s.target, bound⟩, [], true :: cells s.result))
  else
    (s.target == N) && twRunHalt machine s.duration s.state s.left s.right

theorem Segment.right_nonempty (s : Segment (w := w) machine cells)
    (cells_length : ∀ addr, (cells addr).length = w) : ∃ bit rest, s.right = bit :: rest := by
  have length : s.right.length = w - s.head.val := by
    simp only [Segment.right, List.length_drop, List.length_cons, cells_length]
    omega
  have positive : 0 < s.right.length := by have h := s.head.isLt; omega
  cases h : s.right with
  | nil => simp [h] at positive
  | cons bit rest => exact ⟨bit, rest, rfl⟩

theorem Segment.left_length (s : Segment (w := w) machine cells)
    (cells_length : ∀ addr, (cells addr).length = w) : s.left.length = s.head.val + 1 := by
  simp only [Segment.left, List.length_reverse, List.length_take, List.length_cons, cells_length]
  have h := s.head.isLt
  omega

def Segment.start (s : Segment (w := w) machine cells) (base : Int) (L R : List Bool) : ZConfig N :=
  ⟨some s.state, base + s.head.val,
    ⟨s.left ++ L, s.right.headD false, s.right.tail ++ R⟩⟩

def Segment.finish (s : Segment (w := w) machine cells) (bound : s.target < N) (base : Int)
    (L R : List Bool) : ZConfig N :=
  ⟨some ⟨s.target, bound⟩, base - 1, ⟨L, true, cells s.result ++ R⟩⟩

/-- Every checked nonterminal segment has a positive-duration run on every
full tape whose finite controller window has the specified contents. -/
theorem Segment.reaches (s : Segment (w := w) machine cells)
    (cells_length : ∀ addr, (cells addr).length = w) (checked : s.check = true) (bound : s.target < N)
    (base : Int) (L R : List Bool) :
    ∃ k, 0 < k ∧ machine.zsteps k (s.start base L R) = s.finish bound base L R := by
  obtain ⟨bit, rest, right⟩ := s.right_nonempty cells_length
  have replay : twRun1 machine atCap s.duration s.state s.left (bit :: rest) =
      some (⟨s.target, bound⟩, [], true :: cells s.result) := by
    simpa only [Segment.check, bound, ↓reduceDIte, decide_eq_true_eq, right] using checked
  obtain ⟨k, positive, run⟩ := twRun1_sound machine 1 base L R atCap s.duration replay
  refine ⟨k, positive, ?_⟩
  have initial : (⟨some s.state, base + (s.left.length : Int) - (1 : Nat),
      ⟨s.left ++ L, bit, rest ++ R⟩⟩ : ZConfig N) = s.start base L R := by
    rw [Segment.start, right]
    refine ZConfig.ext ?_ ?_ ?_
    · rfl
    · dsimp only
      rw [s.left_length cells_length]
      omega
    · rfl
  rw [initial] at run
  simpa [Segment.finish] using run

/-- The terminal replay also holds with arbitrary exterior cells. -/
theorem Segment.halts (s : Segment (w := w) machine cells)
    (cells_length : ∀ addr, (cells addr).length = w) (checked : s.check = true) (terminal : s.target = N)
    (base : Int) (L R : List Bool) :
    ∃ k, (machine.zsteps k (s.start base L R)).IsHalted := by
  obtain ⟨bit, rest, right⟩ := s.right_nonempty cells_length
  have replay : twRunHalt machine s.duration s.state s.left (bit :: rest) = true := by
    simpa only [Segment.check, terminal, Nat.lt_irrefl, ↓reduceDIte, beq_self_eq_true,
      Bool.true_and, right] using checked
  obtain ⟨k, run⟩ := twRunHalt_sound machine 1 base L R s.duration replay
  refine ⟨k, ?_⟩
  have initial : (⟨some s.state, base + (s.left.length : Int) - (1 : Nat),
      ⟨s.left ++ L, bit, rest ++ R⟩⟩ : ZConfig N) = s.start base L R := by
    rw [Segment.start, right]
    refine ZConfig.ext ?_ ?_ ?_
    · rfl
    · dsimp only
      rw [s.left_length cells_length]
      omega
    · rfl
  rw [initial] at run
  exact run

end OpenTuring.RegisterMachine.UnaryController
