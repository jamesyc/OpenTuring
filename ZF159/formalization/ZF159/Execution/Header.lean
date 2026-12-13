module
public import ZF159.Execution.Comparison
public import OpenTuring.RegisterMachine.Blocks.Transfer

@[expose] public section
namespace ZF159
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ArithmeticModel OpenTuring.Internal
open OpenTuring.RegisterMachine.Blocks.Eight

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (E : Execution program V)

set_option maxHeartbeats 650000

scoped macro "frame_loop" : tactic => `(tactic| (
  rename_i defined
  repeat' apply Language.Definable.all
  apply defined <;> defined_frame))

theorem pop (w t p d : V) :
    E.run 8 (clean w t p 0 d 0) 18 (clean (cantorRight w) t p 0 d (cantorLeft w)) := by
  have unpair := unpair_block E (i := 8) (r := 0) (by decide +kernel)
    (fun x y z => ⟨x,z,t,p,0,d,0,y⟩) (by constructor <;> intros <;> rfl) w
  have move := move_block E (i := 16) (r := 7) (s := 6) (by decide +kernel)
    (fun x y => ⟨cantorRight w,0,t,p,0,d,y,x⟩)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (cantorLeft w) 0
  rw [zero_add] at move
  exact unpair.trans move

theorem read_tag (w t p a d h : V) :
    E.run 25 (clean w t p a d h) 35 (clean w t (cantorRight p) (a+cantorLeft p) d h) :=
  read_block E (i := 25) (r := 4) (by decide +kernel)
    (fun x y z v => ⟨w,z,t,x,v,d,h,y⟩)
    (by intro; constructor <;> intros <;> rfl) (by intros; rfl) (by intros; rfl) p a

theorem ordinary_tag (w t p d h : V) (nz : w ≠ 0) :
    E.run 18 (clean w t p 0 d h) 35 (clean w t (cantorRight p) (cantorLeft p) d h) := by
  rcases zero_or_succ w with rfl | ⟨w,rfl⟩
  · exact False.elim (nz rfl)
  have first : decAt program 18 0 21 19 := by decide +kernel
  have restore : incAt program 21 0 22 := by decide +kernel
  have scratch : decAt program 22 7 2278 25 := by decide +kernel
  have last := read_tag E (w+1) t p 0 d h
  rw [zero_add] at last
  exact (E.dec first _ w rfl).trans ((E.inc restore _).trans ((E.zero scratch _ rfl).trans last))

theorem exposure_tag (t p d h : V) :
    E.run 19 (clean 0 t p 0 d h) 35
      (clean 0 (h+1) (cantorRight (p+h)) (h+cantorLeft (p+h)) d 0) := by
  have test : decAt program 19 2 19 20 := by decide +kernel
  have clear (x : V) : E.run 19 (clean 0 x p 0 d h) 20 (clean 0 0 p 0 d h) := by
    induction x using E.induction with
    | defined => frame_loop
    | zero => exact E.zero test _ rfl
    | succ x ih => exact (E.dec test _ x rfl).trans ih
  have seed : incAt program 20 2 23 := by decide +kernel
  have drain : decAt program 23 6 24 25 := by decide +kernel
  have tickT : incAt program 24 2 2272 := by decide +kernel
  have tickA : incAt program 2272 4 2273 := by decide +kernel
  have tickL : incAt program 2273 3 23 := by decide +kernel
  have fill (x y z cursor : V) :
      E.run 23 (clean 0 y cursor z d x) 25 (clean 0 (y+x) (cursor+x) (z+x) d 0) := by
    induction x using E.induction generalizing y z cursor with
    | defined => frame_loop
    | zero => simpa only [add_zero] using E.zero drain (clean 0 y cursor z d 0) rfl
    | succ x ih =>
      rw [← add_assoc y x 1, add_right_comm y x 1, ← add_assoc z x 1, add_right_comm z x 1,
        ← add_assoc cursor x 1, add_right_comm cursor x 1]
      exact (E.dec drain _ x rfl).trans
        ((E.inc tickT _).trans ((E.inc tickA _).trans ((E.inc tickL _).trans (ih _ _ _))))
  have more := fill h 1 0 p
  rw [zero_add, add_comm 1 h] at more
  have one : E.run 20 (clean 0 (0:V) p 0 d h) 23 (clean 0 1 p 0 d h) := by
    have inc := E.inc seed (clean 0 (0:V) p 0 d h)
    change E.run 20 (clean 0 0 p 0 d h) 23 (clean 0 (0+1) p 0 d h) at inc
    simpa only [zero_add] using inc
  exact (clear t).trans (one.trans (more.trans (read_tag E ..)))

theorem tag_axiom (w t p a d h : V) :
    E.run 35 (clean w t p (a+1+1) d h) 37 (clean w t p a d h) := by
  have first : decAt program 35 4 36 2264 := by decide +kernel
  have second : decAt program 36 4 37 2187 := by decide +kernel
  exact (E.dec first _ (a+1) rfl).trans (E.dec second _ a rfl)

end ZF159
