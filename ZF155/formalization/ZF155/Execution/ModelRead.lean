module
public import ZF155.Execution.ModelWalk
public import ZF155.Search.Dispatch

@[expose] public section
namespace ZF155.Model
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal OpenTuring.ArithmeticModel
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable section

open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.NativePA OpenTuring.RegisterMachine.ModelTransfer
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure
local instance : PAModel V := model

set_option maxHeartbeats 1400000

theorem restart (t p a d h : V) :
    Walk 20 (clean 0 t p a d h) 31 (clean 0 (h+1) (p+h) (a+h) (d+h) 0) := by
  have first : decAt 20 0 25 26 := by decide +kernel
  have clear (x : V) : Walk 26 (clean 0 x p a d h) 27 (clean 0 0 p a d h) := by
    have test : decAt 26 2 26 27 := by decide +kernel
    induction x using OpenTuring.ArithmeticModel.induction with
    | defined => model_loop
    | zero => exact Walk.zero test _ rfl
    | succ x ih => exact (Walk.dec test _ x rfl).trans ih
  have fill (x y f : V) : Walk 27 ⟨0,0,y,p,a,d,x,f⟩ 23 ⟨0,0,y+x+1,p,a,d,0,f+x⟩ := by
    have j : jumpAt 27 21 := by decide +kernel
    have l : incAt 21 2 28 := by decide +kernel
    have k : decAt 28 6 22 23 := by decide +kernel
    have m : incAt 22 7 27 := by decide +kernel
    induction x using OpenTuring.ArithmeticModel.induction generalizing y f with
    | defined => model_loop
    | zero => simp only [add_zero]; exact (Walk.jump j _).trans ((Walk.inc l _).trans (Walk.zero k _ rfl))
    | succ x ih =>
      rw [← add_assoc y x 1, add_right_comm y x 1, ← add_assoc f x 1, add_right_comm f x 1]
      exact (Walk.jump j _).trans ((Walk.inc l _).trans
        ((Walk.dec k _ x rfl).trans ((Walk.inc m _).trans (ih _ _))))
  have spread (x u v z : V) :
      Walk 23 ⟨0,0,h+1,u,v,z,0,x⟩ 31 (clean 0 (h+1) (u+x) (v+x) (z+x) 0) := by
    have k : decAt 23 7 30 31 := by decide +kernel
    have l : incAt 30 3 24 := by decide +kernel
    have m : incAt 24 5 29 := by decide +kernel
    have n : incAt 29 4 23 := by decide +kernel
    induction x using OpenTuring.ArithmeticModel.induction generalizing u v z with
    | defined => model_loop
    | zero => simp only [add_zero]; exact Walk.zero k _ rfl
    | succ x ih =>
      rw [← add_assoc u x 1, add_right_comm u x 1, ← add_assoc v x 1, add_right_comm v x 1,
        ← add_assoc z x 1, add_right_comm z x 1]
      exact (Walk.dec k _ x rfl).trans ((Walk.inc l _).trans
        ((Walk.inc m _).trans ((Walk.inc n _).trans (ih _ _ _))))
  have mid := fill h 0 0
  rw [zero_add] at mid
  exact (Walk.zero first _ rfl).trans ((clear t).trans (mid.trans (spread h p a d)))

theorem dispatch (w t p d h : V) (nz : w ≠ 0) :
    Walk 20 (clean w t p 0 d h) 41 (clean w t (cantorRight p) (cantorLeft p) d h) := by
  rcases zero_or_succ w with rfl | ⟨w,rfl⟩
  · exact False.elim (nz rfl)
  have first : decAt 20 0 25 26 := by decide +kernel
  have inc : incAt 25 0 23 := by decide +kernel
  have test : decAt 23 7 30 31 := by decide +kernel
  have read := read_block (i := 31) (r := 4) (by decide +kernel)
    (fun x y z v => ⟨w+1,z,t,x,v,d,h,y⟩)
    (by intro; constructor <;> intros <;> rfl) (by intros; rfl) (by intros; rfl) p 0
  rw [zero_add] at read
  exact (Walk.dec first _ w rfl).trans ((Walk.inc inc _).trans ((Walk.zero test _ rfl).trans read))

theorem ax_branch (w t p a d h : V) :
    Walk 41 (clean w t p (a+1+1) d h) 43 (clean w t p a d h) := by
  have first : decAt 41 4 42 2305 := by decide +kernel
  have second : decAt 42 4 43 2249 := by decide +kernel
  exact (Walk.dec first _ (a+1) rfl).trans (Walk.dec second _ a rfl)

theorem two_more {x : V} (b : 2 ≤ x) : ∃ a, x = a+1+1 := by
  obtain ⟨a,eq⟩ := le_iff_exists_add.mp b
  rw [add_comm, ← one_add_one_eq_two, ← add_assoc] at eq
  exact ⟨a,eq⟩

end
end ZF155.Model
