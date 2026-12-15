module
public import OpenTuring.Encoding.Pairing.Cantor
@[expose] public section

/-! Arithmetic loop invariants, independent of register names and program labels.
The relation supplied by a compiler proof can mean a structured subtree run,
a finite trace, or execution inside another model. No execution is computed here.
-/

namespace OpenTuring.RegisterMachine.LoopInvariant

/-- A loop consumes one unit of fuel while advancing an accumulator index.
`state` may update several registers at once; `finish` records its exit effect. -/
theorem countdown {S : Type u} (run : S → S → Prop)
    (state : Nat → Nat → S) (finish : Nat → S)
    (stop : ∀ a, run (state 0 a) (finish a))
    (step : ∀ n a target, run (state n (a + 1)) target → run (state (n + 1) a) target)
    (n a : Nat) : run (state n a) (finish (a + n)) := by
  induction n generalizing a with
  | zero => simpa only [Nat.add_zero] using stop a
  | succ n ih =>
    apply step
    simpa only [Nat.add_assoc, Nat.add_comm 1 n] using ih (a + 1)

open OpenTuring.Encoding.Pairing.Cantor

/-- Correctness of diagonal Cantor unpairing from its two arithmetic phases.
The first phase finishes within a diagonal; the second crosses a complete
diagonal. Register placement and physical execution are separate obligations. -/
theorem cantor_unpair {S : Type u} (run : S → S → Prop) (state : Nat → Nat → Nat → S)
    (within : ∀ k c a, k ≤ c → run (state k c a) (state 0 (c - k) (a + k)))
    (cross : ∀ c a k x y, run (state k (c + a + 1) 0) (state 0 x y) →
      run (state (k + (c + 1)) c a) (state 0 x y))
    (w : Nat) : run (state w 0 0) (state 0 (unpair w).1 (unpair w).2) := by
  let x := (unpair w).1
  let y := (unpair w).2
  have paired : triangle (x + y) + y = w := by
    simpa only [← pair_as_triangle] using pair_unpair w
  have loop : ∀ remaining d, d + remaining = x + y →
      run (state (triangle (x + y) - triangle d + y) d 0) (state 0 x y) := by
    intro remaining
    induction remaining with
    | zero =>
      intro d hd
      have eq : d = x + y := by omega
      subst d
      simpa only [Nat.sub_self, Nat.zero_add, Nat.add_sub_cancel]
        using within y (x + y) 0 (by omega)
    | succ n ih =>
      intro d hd
      have bound : triangle (d + 1) ≤ triangle (x + y) := triangle_monotone (by omega)
      have increment : triangle (d + 1) = triangle d + (d + 1) := rfl
      have rest : triangle (x + y) - triangle d + y =
          (triangle (x + y) - triangle (d + 1) + y) + (d + 1) := by omega
      rw [rest]
      exact cross d 0 _ x y (by simpa only [Nat.add_zero] using ih (d + 1) (by omega))
  simpa only [triangle, Nat.sub_zero, paired] using loop (x + y) 0 (by omega)

/-- A unit of fuel advances one Cantor edge. Only a stop, a wrap at the
axis and a step along a diagonal depend on the concrete execution relation. -/
theorem cantor_unpair_edges {S : Type u} (run : S → S → Prop) (state : Nat → Nat → Nat → S)
    (stop : ∀ x y, run (state 0 x y) (state 0 x y))
    (wrap : ∀ n y target, run (state n (y + 1) 0) target → run (state (n + 1) 0 y) target)
    (next : ∀ n x y target, run (state n x (y + 1)) target →
      run (state (n + 1) (x + 1) y) target)
    (w : Nat) : run (state w 0 0) (state 0 (unpair w).1 (unpair w).2) := by
  let file := fun n q => state n (unpair q).1 (unpair q).2
  suffices ran : run (file w 0) (file 0 (0 + w)) by
    simpa only [file, unpair_zero, Nat.zero_add] using ran
  refine countdown run file (file 0) (fun _ => stop _ _) ?_ w 0
  intro n q target
  dsimp only [file]
  rw [unpair_succ]
  rcases unpair q with ⟨x, y⟩
  cases x with
  | zero => exact wrap n y target
  | succ x => exact next n x y target

end OpenTuring.RegisterMachine.LoopInvariant
