module
public import ZF159.Execution.Commands

@[expose] public section
namespace ZF159
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ArithmeticModel OpenTuring.Internal
open OpenTuring.RegisterMachine.Blocks.Eight
open OpenTuring.Calculus.GuardedHull

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (E : Execution program V)
open scoped Classical

set_option maxHeartbeats 1100000

/-- Both comparisons are destructive. Equality with H has priority and
retains the copied parameter in the scratch register for the biased read. -/
private theorem guard (w t p a d h : V) :
    E.run 2165 (clean w t p a d h)
      (if h = a ∨ d = a then 2187 else 2238)
      ⟨w, if h = a then a else 0, t, p, 0, if h = a then d else 0, 0, 0⟩ := by
  have copy := move_double_block E (i := 2165) (r := 4) (s := 1) (t := 7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x y z => ⟨w,y,t,p,x,d,h,z⟩) (by constructor <;> intros <;> rfl) a 0 0
  have first := firstGuard.run E (by decide +kernel) w a t p 0 d h a
  change E.run 2168 ⟨w,a,t,p,0,d,h,a⟩ (if h = a then 2175 else 2178)
    ⟨w,a,t,p,0,d,0,0⟩ at first
  rw [zero_add] at copy
  refine copy.trans (first.trans ?_)
  by_cases he : h = a
  · simp only [he, ↓reduceIte, true_or]
    have dest : decAt program 2175 4 2178 2187 := by decide +kernel
    exact E.zero dest _ rfl
  · have drain (x y : V) :
        E.run 2178 ⟨w,a,t,p,0,x,y,0⟩ 2176 ⟨w,a,t,p,0,0,y+x,0⟩ := by
      have test : decAt program 2178 5 2179 2176 := by decide +kernel
      have inc : incAt program 2179 6 2178 := by decide +kernel
      induction x using E.induction generalizing y with
      | defined => frame_loop
      | zero => simpa only [add_zero] using E.zero test ⟨w,a,t,p,0,0,y,0⟩ rfl
      | succ x ih =>
        rw [← add_assoc y x 1, add_right_comm y x 1]
        exact (E.dec test _ x rfl).trans ((E.inc inc _).trans (ih _))
    have move (x y : V) :
        E.run 2176 ⟨w,x,t,p,0,0,d,y⟩ 2180 ⟨w,0,t,p,0,0,d,y+x⟩ := by
      have test : decAt program 2176 1 2177 2180 := by decide +kernel
      have inc : incAt program 2177 7 2176 := by decide +kernel
      induction x using E.induction generalizing y with
      | defined => frame_loop
      | zero => simpa only [add_zero] using E.zero test ⟨w,0,t,p,0,0,d,y⟩ rfl
      | succ x ih =>
        rw [← add_assoc y x 1, add_right_comm y x 1]
        exact (E.dec test _ x rfl).trans ((E.inc inc _).trans (ih _))
    have second := secondGuard.run E (by decide +kernel) w 0 t p 0 0 d a
    have moved := (drain d 0).trans (show
      E.run 2176 ⟨w,a,t,p,0,0,0+d,0⟩ 2180 ⟨w,0,t,p,0,0,d,a⟩ by
        simpa only [zero_add] using move a 0)
    simpa only [he, ite_false, false_or, secondGuard] using moved.trans second

theorem axiom_collision (w t p a d h : V) (hit : h = a ∨ d = a) :
    let input := cantor 0 (if h = a then a else 0) + p
    let q := (if h = a then d else 0) + cantorLeft input
    E.run 2165 (clean w t p a d h) 18
      (clean (cantorRight w) 0 (cantorRight input) 0 q (cantorLeft w)) := by
  intro input q
  have test := guard E w t p a d h
  rw [ite_eq_left hit] at test
  have next := detach E w t p (if h = a then a else 0) (if h = a then d else 0) 0
  have miss : (0:V) ≠ cI t q := by
    unfold cI
    exact Ne.symm (ne_of_gt (by
      exact lt_of_lt_of_le (by simp : (0:V) < 4) (by simp)))
  change E.run 2187 _ 18 (if (0:V) = cI t q then _ else _) at next
  rw [ite_eq_right miss] at next
  exact test.trans next

theorem axiom_double_miss (w t p a d h : V) (hd : h ≠ a) (dd : d ≠ a) :
    E.run 2165 (clean w t p a d h) 18 (clean (cantor t w) 0 p 0 0 0) := by
  have test := guard E w t p a d h
  simp only [ite_eq_right hd, ite_eq_right (show ¬ (h = a ∨ d = a) from fun e => e.elim hd dd)] at test
  exact test.trans (accept E w t p 0)

end ZF159
