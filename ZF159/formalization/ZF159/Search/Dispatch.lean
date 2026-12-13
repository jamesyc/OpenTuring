module
public import ZF159.Execution.Axiom

@[expose] public section
namespace ZF159
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ArithmeticModel OpenTuring.Internal
open OpenTuring.RegisterMachine.Blocks.Eight
open OpenTuring.Calculus.GuardedHull

structure Frame (V : Type) where
  stack : V
  top : V
  cursor : V
  depth : V
  hypothesis : V

namespace Frame
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable section
open scoped Classical

abbrev bank (f : Frame V) : Bank V := clean f.stack f.top f.cursor 0 f.depth f.hypothesis

/-- Effect of the axiom command after the header has consumed the tag. -/
def axiomNext (f : Frame V) (a : V) : Frame V :=
  let d := f.depth + cantorLeft f.cursor
  let h := f.hypothesis + cantorLeft (cantorRight f.cursor)
  let p := cantorRight (cantorRight f.cursor)
  let w := cantor (cAxA7 a d h f.depth)
      (cantor (cQ f.depth f.hypothesis) (cantor f.top f.stack))
  let v := distribution a d h
  if h = a ∨ d = a then
    let input := cantor 0 (if h = a then a else 0) + p
    ⟨w, 0, cantorRight input, (if h = a then d else 0) + cantorLeft input, v⟩
  else
    ⟨cantor (bundled a d h) (cantor v w), 0, p, 0, 0⟩

/-- Effect of detachment after the header has consumed the tag. -/
def detachNext (f : Frame V) : Frame V :=
  let q := f.depth + cantorLeft f.cursor
  let p := cantorRight f.cursor
  if f.hypothesis = cI f.top q then
    ⟨cantor 0 f.stack, 0, p, q, q⟩
  else
    ⟨cantorRight f.stack, 0, p, q, cantorLeft f.stack⟩

def shiftNext (f : Frame V) : Frame V :=
  ⟨cantorRight f.stack, f.hypothesis, f.cursor, f.depth, cantorLeft f.stack⟩

variable (E : Execution program V)

theorem axiom_run (f : Frame V) (a : V) :
    E.run 35 (clean f.stack f.top f.cursor (a+1+1) f.depth f.hypothesis)
      18 (f.axiomNext a).bank := by
  obtain ⟨w,t,p,d,h⟩ := f
  refine (tag_axiom E w t p a d h).trans ((emit E w t p a d h).trans ?_)
  unfold axiomNext
  dsimp only
  split
  · rename_i eq
    have run := axiom_collision E
      (cantor (distribution a (d+cantorLeft p) (h+cantorLeft (cantorRight p)))
        (cantor (cAxA7 a (d+cantorLeft p) (h+cantorLeft (cantorRight p)) d)
          (cantor (cQ d h) (cantor t w))))
      (bundled a (d+cantorLeft p) (h+cantorLeft (cantorRight p)))
      (cantorRight (cantorRight p)) a _ _ eq
    simpa only [cantorLeft_pair, cantorRight_pair] using run
  · rename_i ne
    exact axiom_double_miss E _ _ _ _ _ _ (fun e => ne (.inl e)) (fun e => ne (.inr e))

theorem detach_run (f : Frame V) :
    E.run 35 (clean f.stack f.top f.cursor 1 f.depth f.hypothesis) 18 f.detachNext.bank := by
  have first : decAt program 35 4 36 2264 := by decide +kernel
  have second : decAt program 36 4 37 2187 := by decide +kernel
  have skip : E.run 35 (clean f.stack f.top f.cursor 1 f.depth f.hypothesis)
      36 f.bank := by
    exact E.dec first _ 0 (zero_add 1).symm
  have rule := detach E f.stack f.top f.cursor 0 f.depth f.hypothesis
  simp only [cantor_zero, zero_add] at rule
  refine skip.trans ((E.zero second _ rfl).trans ?_)
  unfold detachNext
  dsimp only
  by_cases h : f.hypothesis = cI f.top (f.depth + cantorLeft f.cursor)
  · rw [ite_eq_left h] at rule ⊢
    exact rule
  · rw [ite_eq_right h] at rule ⊢
    exact rule

theorem shift_run (f : Frame V) (miss : f.top + f.hypothesis ≠ 1) :
    E.run 35 f.bank 18 f.shiftNext.bank :=
  (E.zero (show decAt program 35 4 36 2264 by decide +kernel) _ rfl).trans
    (shift_continue E _ _ _ _ _ miss)

theorem shift_stop (f : Frame V) (hit : f.top + f.hypothesis = 1) :
    E.run 35 f.bank 7 (clean f.stack f.hypothesis f.cursor 0 f.depth 0) := by
  have test := shift_test E f.stack f.top f.cursor f.depth f.hypothesis
  rw [if_pos hit] at test
  exact (E.zero (show decAt program 35 4 36 2264 by decide +kernel) _ rfl).trans test

theorem packed_tag (f : Frame V) (tag : V) (nz : f.stack ≠ 0) :
    E.run 18 {f with cursor := cantor tag f.cursor}.bank
      35 (clean f.stack f.top f.cursor tag f.depth f.hypothesis) := by
  have run := ordinary_tag E f.stack f.top (cantor tag f.cursor) f.depth f.hypothesis nz
  simpa only [cantorLeft_pair, cantorRight_pair] using run

end
end Frame
end ZF159
