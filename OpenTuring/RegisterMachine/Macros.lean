module

public import OpenTuring.RegisterMachine.Basic
public import OpenTuring.RegisterMachine.LoopInvariant

/-! Native register macros with arbitrary register names and control labels.
Every contract returns a finite run witness. Store views retain all background
registers, and explicit labels allow blocks to be embedded in any program.
-/

@[expose] public section
namespace OpenTuring.RegisterMachine.Macros

variable {Reg : Type u} {Label : Type v} [DecidableEq Reg]
variable {program : Program Reg Label}

/-- A finite native run with both endpoint stores retained. -/
def Walk (program : Program Reg Label) (start finish : State Reg Label) : Prop :=
  ∃ n, PartialRun.advance (step program) start n = some finish

namespace Walk

theorem refl (state : State Reg Label) : Walk program state state := ⟨0, rfl⟩

theorem trans {a b c : State Reg Label} (first : Walk program a b) (second : Walk program b c) :
    Walk program a c := by
  obtain ⟨n, first⟩ := first
  obtain ⟨m, second⟩ := second
  exact ⟨n + m, PartialRun.advance_join first second⟩

theorem inc {pc next : Label} {register : Reg} (row : program pc = .inc register next)
    (registers : Reg → Nat) :
    Walk program ⟨pc, registers⟩ ⟨next, Store.set registers register (registers register + 1)⟩ := by
  exact ⟨1, by simp [PartialRun.advance, step, row]⟩

theorem zero {pc positive next : Label} {register : Reg}
    (row : program pc = .decNZ register next positive) (registers : Reg → Nat)
    (value : registers register = 0) : Walk program ⟨pc, registers⟩ ⟨next, registers⟩ := by
  exact ⟨1, by simp [PartialRun.advance, step, row, value]⟩

theorem dec {pc next zero : Label} {register : Reg}
    (row : program pc = .decNZ register zero next) (registers : Reg → Nat)
    (value : Nat) (positive : registers register = value + 1) :
    Walk program ⟨pc, registers⟩ ⟨next, Store.set registers register value⟩ := by
  exact ⟨1, by simp [PartialRun.advance, step, row, positive]⟩

end Walk

/-- A two-register store view, with the remaining registers fixed. -/
structure TwoView (f : Nat → Nat → Reg → Nat) (first second : Reg) : Prop where
  get1 : ∀ x y, f x y first = x
  get2 : ∀ x y, f x y second = y
  put1 : ∀ x y z, Store.set (f x y) first z = f z y
  put2 : ∀ x y z, Store.set (f x y) second z = f x z

/-- A three-register store view, with the remaining registers fixed. -/
structure ThreeView (f : Nat → Nat → Nat → Reg → Nat) (first second third : Reg) : Prop where
  get1 : ∀ x y z, f x y z first = x
  get2 : ∀ x y z, f x y z second = y
  get3 : ∀ x y z, f x y z third = z
  put1 : ∀ x y z v, Store.set (f x y z) first v = f v y z
  put2 : ∀ x y z v, Store.set (f x y z) second v = f x v z
  put3 : ∀ x y z v, Store.set (f x y z) third v = f x y v

/-- A single-register countdown, preserving the caller's entire store frame. -/
theorem clear {register : Reg} {test exit : Label}
    (row : program test = .decNZ register exit test)
    (f : Nat → Reg → Nat) (get : ∀ x, f x register = x)
    (put : ∀ x y, Store.set (f x) register y = f y) (value : Nat) :
    Walk program ⟨test, f value⟩ ⟨exit, f 0⟩ := by
  induction value with
  | zero => exact Walk.zero row _ (get _)
  | succ value ih =>
      refine (Walk.dec row _ value (get _)).trans ?_
      rw [put]
      exact ih

/-- A decrement/increment transfer loop, with an arbitrary exit label. -/
theorem move {source target : Reg} {test add exit : Label}
    (testRow : program test = .decNZ source exit add)
    (addRow : program add = .inc target test)
    (f : Nat → Nat → Reg → Nat) (view : TwoView f source target) (x y : Nat) :
    Walk program ⟨test, f x y⟩ ⟨exit, f 0 (y + x)⟩ := by
  induction x generalizing y with
  | zero => simpa only [Nat.add_zero] using Walk.zero testRow (f 0 y) (view.get1 ..)
  | succ x ih =>
      refine (Walk.dec testRow (f (x + 1) y) x (view.get1 ..)).trans ?_
      rw [view.put1]
      refine (Walk.inc addRow (f x y)).trans ?_
      rw [view.get2, view.put2]
      simpa only [Nat.add_assoc, Nat.add_comm 1 x] using ih (y + 1)

/-- Drain one source into two distinct view coordinates. -/
theorem copy {source first second : Reg} {test addFirst addSecond exit : Label}
    (testRow : program test = .decNZ source exit addFirst)
    (firstRow : program addFirst = .inc first addSecond)
    (secondRow : program addSecond = .inc second test)
    (f : Nat → Nat → Nat → Reg → Nat) (view : ThreeView f source first second) (x y z : Nat) :
    Walk program ⟨test, f x y z⟩ ⟨exit, f 0 (y + x) (z + x)⟩ := by
  induction x generalizing y z with
  | zero => simpa only [Nat.add_zero] using Walk.zero testRow (f 0 y z) (view.get1 ..)
  | succ x ih =>
      refine (Walk.dec testRow (f (x + 1) y z) x (view.get1 ..)).trans ?_
      rw [view.put1]
      refine (Walk.inc firstRow (f x y z)).trans ?_
      rw [view.get2, view.put2]
      refine (Walk.inc secondRow (f x (y + 1) z)).trans ?_
      rw [view.get3, view.put3]
      simpa only [Nat.add_assoc, Nat.add_comm 1 x] using ih (y + 1) (z + 1)

/-- Drain one source and add twice its value to a single destination.
The two increments target the same register, so only a two-register view is required. -/
theorem double {source target : Reg} {test addFirst addSecond exit : Label}
    (testRow : program test = .decNZ source exit addFirst)
    (firstRow : program addFirst = .inc target addSecond)
    (secondRow : program addSecond = .inc target test)
    (f : Nat → Nat → Reg → Nat) (view : TwoView f source target) (x y : Nat) :
    Walk program ⟨test, f x y⟩ ⟨exit, f 0 (y + 2 * x)⟩ := by
  induction x generalizing y with
  | zero => simpa only [Nat.mul_zero, Nat.add_zero] using Walk.zero testRow (f 0 y) (view.get1 ..)
  | succ x ih =>
      refine (Walk.dec testRow (f (x + 1) y) x (view.get1 ..)).trans ?_
      rw [view.put1]
      refine (Walk.inc firstRow (f x y)).trans ?_
      rw [view.get2, view.put2]
      refine (Walk.inc secondRow (f x (y + 1))).trans ?_
      rw [view.get2, view.put2]
      have same : y + 1 + 1 + 2 * x = y + 2 * (x + 1) := by omega
      simpa only [same] using ih (y + 1 + 1)


/-- Six arithmetic control sites for Cantor pairing. The final zero branch
may leave at any caller-selected label. -/
abbrev PairCode (program : Program Reg Label) (output top work : Reg)
    (site : Fin 6 → Label) (exit : Label) : Prop :=
  program (site 0) = .inc top (site 1) ∧
  program (site 1) = .decNZ work (site 3) (site 2) ∧
  program (site 2) = .inc output (site 0) ∧
  program (site 3) = .decNZ top (site 5) (site 4) ∧
  program (site 4) = .inc work (site 3) ∧
  program (site 5) = .decNZ work exit (site 1)

/-- The pairing core computes Cantor pairing and clears its two input registers. -/
theorem pair {output top work : Reg} {site : Fin 6 → Label} {exit : Label}
    (code : PairCode program output top work site exit)
    (f : Nat → Nat → Nat → Reg → Nat) (view : ThreeView f output top work) (t w : Nat) :
    Walk program ⟨site 0, f 0 t w⟩
      ⟨exit, f (OpenTuring.Encoding.Pairing.Cantor.pair t w) 0 0⟩ := by
  let P := OpenTuring.Encoding.Pairing.Cantor.pair
  obtain ⟨incTop, testWork, incOutput, testTop, incWork, finalTest⟩ := code
  have fill (z x y : Nat) : Walk program ⟨site 1, f x y z⟩ ⟨site 3, f (x + z) (y + z) 0⟩ := by
    exact copy testWork incOutput incTop (fun a b c => f b c a)
      ⟨(fun _ _ _ => view.get3 ..), (fun _ _ _ => view.get1 ..), (fun _ _ _ => view.get2 ..),
       (fun _ _ _ _ => view.put3 ..), (fun _ _ _ _ => view.put1 ..), (fun _ _ _ _ => view.put2 ..)⟩ z x y
  have transfer (y x z : Nat) : Walk program ⟨site 3, f x y z⟩ ⟨site 5, f x 0 (z + y)⟩ :=
    move testTop incWork (fun a b => f x a b)
      ⟨(fun _ _ => view.get2 ..), (fun _ _ => view.get3 ..),
       (fun _ _ _ => view.put2 ..), (fun _ _ _ => view.put3 ..)⟩ y z
  have accumulate (n x : Nat) : Walk program ⟨site 1, f x 0 n⟩ ⟨exit, f (x + P n 0) 0 0⟩ := by
    induction n generalizing x with
    | zero =>
        have trivialPair : P 0 0 = 0 := rfl
        rw [trivialPair, Nat.add_zero]
        exact (Walk.zero testWork _ (view.get3 ..)).trans
          ((Walk.zero testTop _ (view.get2 ..)).trans (Walk.zero finalTest _ (view.get3 ..)))
    | succ n ih =>
        refine (fill (n + 1) x 0).trans ((transfer _ _ 0).trans ?_)
        simp only [Nat.zero_add]
        refine (Walk.dec finalTest _ n (view.get3 ..)).trans ?_
        rw [view.put3]
        have triangular : P (n + 1) 0 = P n 0 + n + 1 := by
          simp only [P, OpenTuring.Encoding.Pairing.Cantor.pair_as_triangle, Nat.add_zero,
            OpenTuring.Encoding.Pairing.Cantor.triangle_succ]
        have reorder : x + P (n + 1) 0 = (x + (n + 1)) + P n 0 := by rw [triangular]; omega
        rw [reorder]
        exact ih _
  refine (Walk.inc incTop _).trans ?_
  rw [view.get2, view.put2]
  refine (fill w 0 (t + 1)).trans ((transfer _ _ 0).trans ?_)
  simp only [Nat.zero_add]
  have sum : t + 1 + w = (t + w) + 1 := by omega
  rw [sum]
  refine (Walk.dec finalTest _ (t + w) (view.get3 ..)).trans ?_
  rw [view.put3]
  have value : w + P (t + w) 0 = OpenTuring.Encoding.Pairing.Cantor.pair t w := by
    simp only [P, OpenTuring.Encoding.Pairing.Cantor.pair_as_triangle, Nat.add_zero]
    omega
  simpa only [value] using accumulate (t + w) w

/-- Eight arithmetic control sites for diagonal Cantor unpairing. -/
abbrev UnpairCode (program : Program Reg Label) (input work temporary : Reg)
    (site : Fin 8 → Label) (exit : Label) : Prop :=
  program (site 0) = .decNZ input (site 6) (site 1) ∧
  program (site 1) = .decNZ work (site 3) (site 2) ∧
  program (site 2) = .inc temporary (site 0) ∧
  program (site 3) = .decNZ temporary (site 5) (site 4) ∧
  program (site 4) = .inc work (site 3) ∧
  program (site 5) = .inc work (site 0) ∧
  program (site 6) = .decNZ temporary exit (site 7) ∧
  program (site 7) = .inc input (site 6)

/-- The unpair core follows the shared Cantor diagonal successor recurrence
for an arbitrary initial diagonal coordinate. -/
theorem unpair_loop {input work temporary : Reg} {site : Fin 8 → Label} {exit : Label}
    (code : UnpairCode program input work temporary site exit)
    (f : Nat → Nat → Nat → Reg → Nat) (view : ThreeView f input work temporary)
    (n x y : Nat) :
    Walk program ⟨site 0, f n x y⟩
      ⟨site 6, f 0 (OpenTuring.Encoding.Pairing.Cantor.advanceLoop n (x, y)).1
        (OpenTuring.Encoding.Pairing.Cantor.advanceLoop n (x, y)).2⟩ := by
  obtain ⟨testInput, testWork, incTemporary, testTemporary, incWork, nextDiagonal, _, _⟩ := code
  have reset (y n : Nat) : Walk program ⟨site 3, f n 0 y⟩ ⟨site 5, f n y 0⟩ := by
    simpa only [Nat.zero_add] using move testTemporary incWork (fun a b => f n b a)
      ⟨(fun _ _ => view.get3 ..), (fun _ _ => view.get2 ..),
       (fun _ _ _ => view.put3 ..), (fun _ _ _ => view.put2 ..)⟩ y 0
  induction n generalizing x y with
  | zero => exact Walk.zero testInput _ (view.get1 ..)
  | succ n ih =>
      refine (Walk.dec testInput _ n (view.get1 ..)).trans ?_
      rw [view.put1]
      cases x with
      | zero =>
          refine (Walk.zero testWork _ (view.get2 ..)).trans ((reset y n).trans ?_)
          refine (Walk.inc nextDiagonal _).trans ?_
          rw [view.get2, view.put2]
          simpa only [OpenTuring.Encoding.Pairing.Cantor.advanceLoop,
            OpenTuring.Encoding.Pairing.Cantor.advance, ite_true] using ih (y + 1) 0
      | succ x =>
          refine (Walk.dec testWork _ x (view.get2 ..)).trans ?_
          rw [view.put2]
          refine (Walk.inc incTemporary _).trans ?_
          rw [view.get3, view.put3]
          simpa only [OpenTuring.Encoding.Pairing.Cantor.advanceLoop,
            OpenTuring.Encoding.Pairing.Cantor.advance, Nat.succ_ne_zero, ite_false,
            Nat.add_sub_cancel] using ih x (y + 1)

/-- The unpair macro computes both inverse Cantor coordinates and clears its
temporary register. The argument is unbounded and uses an exact finite run. -/
theorem unpair {input work temporary : Reg} {site : Fin 8 → Label} {exit : Label}
    (code : UnpairCode program input work temporary site exit)
    (f : Nat → Nat → Nat → Reg → Nat) (view : ThreeView f input work temporary) (n : Nat) :
    Walk program ⟨site 0, f n 0 0⟩
      ⟨exit, f (OpenTuring.Encoding.Pairing.Cantor.unpair n).2
        (OpenTuring.Encoding.Pairing.Cantor.unpair n).1 0⟩ := by
  have loop := unpair_loop code f view n 0 0
  rw [OpenTuring.Encoding.Pairing.Cantor.advanceLoop_unpair] at loop
  refine loop.trans ?_
  obtain ⟨_, _, _, _, _, _, testTemporary, incInput⟩ := code
  simpa only [Nat.zero_add] using move testTemporary incInput
    (fun a b => f b (OpenTuring.Encoding.Pairing.Cantor.unpair n).1 a)
    ⟨(fun _ _ => view.get3 ..), (fun _ _ => view.get1 ..),
     (fun _ _ _ => view.put3 ..), (fun _ _ _ => view.put1 ..)⟩
    (OpenTuring.Encoding.Pairing.Cantor.unpair n).2 0

end OpenTuring.RegisterMachine.Macros
