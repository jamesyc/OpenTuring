module
public import OpenTuring.RegisterMachine.Blocks.Views

@[expose] public section
namespace OpenTuring.RegisterMachine.Blocks.Eight
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ArithmeticModel OpenTuring.Internal
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {N : Nat} [NeZero N] {program : Program Reg (Fin N)}
variable (E : Execution program V)
noncomputable section

local instance : ℒₒᵣ-function₂ (cantor (V := V)) :=
  sigma_definable (n := 0) (by infer_instance)

theorem pair_block {i : Nat} {r : Reg} (code : PairBlock program i r)
    (f : V → V → V → Bank V) (v : Triple f r 2 7) (t w : V) :
    E.run i (f 0 t w) (i+6) (f (cantor t w) 0 0) := by
  obtain ⟨a,b,c,d,e,g⟩ := code
  have fill (z x y : V) : E.run (i+1) (f x y z) (i+3) (f (x+z) (y+z) 0) := by
    induction z using E.induction generalizing x y with
    | defined => defined_triple v
    | zero => simp only [add_zero]; exact E.zero b _ (v.get3 ..)
    | succ z ih =>
      refine (E.dec b _ z (v.get3 ..)).trans ?_
      rw [v.put3]
      refine (E.inc c _).trans ?_
      rw [v.get1, v.put1]
      refine (E.inc a _).trans ?_
      rw [v.get2, v.put2]
      simpa only [add_assoc,add_comm,add_left_comm] using ih (x+1) (y+1)
  have move (y x z : V) : E.run (i+3) (f x y z) (i+5) (f x 0 (z+y)) := by
    induction y using E.induction generalizing z with
    | defined => defined_triple v
    | zero => simp only [add_zero]; exact E.zero d _ (v.get2 ..)
    | succ y ih =>
      refine (E.dec d _ y (v.get2 ..)).trans ?_
      rw [v.put2]
      refine (E.inc e _).trans ?_
      rw [v.get3, v.put3]
      simpa only [add_assoc, add_comm 1 y] using ih (z+1)
  have accumulate (n x : V) : E.run (i+1) (f x 0 n) (i+6) (f (x+cantor n 0) 0 0) := by
    induction n using E.induction generalizing x with
    | defined => defined_triple v
    | zero =>
      rw [cantor_zero,add_zero]
      exact (E.zero b _ (v.get3 ..)).trans ((E.zero d _ (v.get2 ..)).trans
        (E.zero g _ (v.get3 ..)))
    | succ n ih =>
      refine (fill (n+1) x 0).trans ((move _ _ 0).trans ?_)
      rw [zero_add, zero_add]
      refine (E.dec g _ n (v.get3 ..)).trans ?_
      rw [v.put3, cantor_wrap, cantor_factor 0 n, zero_add,
        show x + (cantor n 0 + n + 1) = x + (n+1) + cantor n 0 by ac_rfl]
      exact ih _
  refine (E.inc a _).trans ?_
  rw [v.get2, v.put2]
  refine (fill w 0 (t+1)).trans ((move _ _ 0).trans ?_)
  rw [zero_add, zero_add, add_right_comm t 1]
  refine (E.dec g _ (t+w) (v.get3 ..)).trans ?_
  rw [v.put3, cantor_factor, add_comm (cantor _ _)]
  exact accumulate _ _

set_option maxHeartbeats 600000 in
/-- Resume the inverse-pair loop from an arbitrary diagonal coordinate. -/
theorem unpair_offset_block {i : Nat} {r : Reg} (code : UnpairBlock program i r)
    (f : V → V → V → Bank V) (v : Triple f r 7 1) (n x y : V) :
    E.run i (f n x y) (i+8)
      (f (cantorRight (cantor x y+n)) (cantorLeft (cantor x y+n)) 0) := by
  obtain ⟨a,b,c,d,e,g,h,l⟩ := code
  have move (y x z : V) : E.run (i+3) (f x z y) i (f x (z+y+1) 0) := by
    induction y using E.induction generalizing z with
    | defined => defined_triple v
    | zero =>
      refine (E.zero d _ (v.get3 ..)).trans ?_
      simpa only [v.get2, v.put2, add_zero] using E.inc g (f x z 0)
    | succ y ih =>
      refine (E.dec d _ y (v.get3 ..)).trans ?_
      rw [v.put3]
      refine (E.inc e _).trans ?_
      rw [v.get2, v.put2]
      simpa only [add_assoc, add_comm 1 y] using ih (z+1)
  have finish (y x z : V) : E.run (i+6) (f x z y) (i+8) (f (x+y) z 0) := by
    induction y using E.induction generalizing x with
    | defined => defined_triple v
    | zero => simp only [add_zero]; exact E.zero h _ (v.get3 ..)
    | succ y ih =>
      refine (E.dec h _ y (v.get3 ..)).trans ?_
      rw [v.put3]
      refine (E.inc l _).trans ?_
      rw [v.get1, v.put1]
      simpa only [add_assoc, add_comm 1 y] using ih (x+1)
  induction n using E.induction generalizing x y with
  | defined => defined_triple v
  | zero =>
    refine (E.zero a _ (v.get1 ..)).trans ?_
    simpa only [add_zero, cantorLeft_pair, cantorRight_pair, zero_add] using finish y 0 x
  | succ n ih =>
    refine (E.dec a _ n (v.get1 ..)).trans ?_
    rw [v.put1]
    rcases zero_or_succ x with rfl | ⟨x,rfl⟩
    · rw [← add_assoc, add_right_comm (cantor 0 y), ← cantor_wrap]
      refine (E.zero b _ (v.get2 ..)).trans ((move y n 0).trans ?_)
      rw [zero_add]
      exact ih (y+1) 0
    · rw [← add_assoc, add_right_comm (cantor (x+1) y), ← cantor_next]
      refine (E.dec b _ x (v.get2 ..)).trans ?_
      rw [v.put2]
      refine (E.inc c _).trans ?_
      rw [v.get3, v.put3]
      exact ih x (y+1)

theorem unpair_block {i : Nat} {r : Reg} (code : UnpairBlock program i r)
    (f : V → V → V → Bank V) (v : Triple f r 7 1) (w : V) :
    E.run i (f w 0 0) (i+8) (f (cantorRight w) (cantorLeft w) 0) := by
  simpa only [cantor_zero, zero_add] using unpair_offset_block E code f v w 0 0

end

end OpenTuring.RegisterMachine.Blocks.Eight
