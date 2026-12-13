module
public import ZF155.Execution.ModelWalk

@[expose] public section
namespace ZF155.Model
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal OpenTuring.ArithmeticModel
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable section

open scoped Classical
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.NativePA OpenTuring.RegisterMachine.ModelTransfer
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure
local instance : PAModel V := model

theorem eight (s : Bank V) : Stops 8 s :=
  arithRMHalts_refl pam_models_PA program _ (show program (label 8) = .halt by decide +kernel)

theorem pop (w t p d : V) :
    Walk 10 (clean w t p 0 d 0) 20 (clean (cantorRight w) t p 0 d (cantorLeft w)) := by
  have first := unpair_block (i := 10) (r := 0) (by decide +kernel)
    (fun x y z => ⟨x,z,t,p,0,d,0,y⟩) (by constructor <;> intros <;> rfl) w
  have last := move_block (i := 18) (r := 7) (s := 6) (by decide +kernel)
    (fun x y => ⟨cantorRight w,0,t,p,0,d,y,x⟩)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (cantorLeft w) 0
  rw [zero_add] at last
  exact first.trans last

set_option maxHeartbeats 1500000

theorem shift_check (w t p d h : V) :
    Walk 2305 (clean w t p 0 d h) (if t+h = 1 then 8 else 10) (clean w h p 0 d 0) := by
  have left := move_block (i := 2305) (r := 2) (s := 7) (by decide +kernel)
    (fun x y => ⟨w,0,x,p,0,d,h,y⟩)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) t 0
  rw [zero_add] at left
  have copy (x y z : V) : Walk 2307 ⟨w,0,y,p,0,d,x,z⟩ 2310 ⟨w,0,y+x,p,0,d,0,z+x⟩ := by
    have k : decAt 2307 6 2308 2310 := by decide +kernel
    have l : incAt 2308 2 2309 := by decide +kernel
    have m : incAt 2309 7 2307 := by decide +kernel
    induction x using OpenTuring.ArithmeticModel.induction generalizing y z with
    | defined => model_loop
    | zero => simp only [add_zero]; exact Walk.zero k _ rfl
    | succ x ih =>
      rw [← add_assoc y x 1, add_right_comm y x 1, ← add_assoc z x 1, add_right_comm z x 1]
      exact (Walk.dec k _ x rfl).trans ((Walk.inc l _).trans ((Walk.inc m _).trans (ih _ _)))
  have mid := copy h 0 t
  have right := move_block (i := 2310) (r := 7) (s := 6) (by decide +kernel)
    (fun x y => ⟨w,0,h,p,0,d,y,x⟩)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (t+h) 0
  rw [zero_add] at mid right
  have inc : incAt 2312 7 0 := by decide +kernel
  have test := compare_block (i := 0) (dead := 9) (diff := 10) (by decide +kernel) w h p 0 d (t+h) 1
  have bump := Walk.inc inc (clean w h p 0 d (t+h))
  change Walk _ _ 0 ⟨w,0,h,p,0,d,t+h,0+1⟩ at bump
  rw [zero_add] at bump
  exact left.trans (mid.trans (right.trans (bump.trans test)))

theorem shift (w t p d h : V) :
    Walk 2305 (clean w t p 0 d h) 20 (clean (cantorRight w) h p 0 d (cantorLeft w)) := by
  have test := shift_check w t p d h
  split at test
  · exact fun _ => test (eight _)
  · exact test.trans (pop _ _ _ _)

theorem apply_rule (w t p d h : V) :
    let u := d + cantorLeft p
    let hit := h = cI t u
    Walk 2249 (clean w t p 0 d h) 20
      (clean (cantorRight w) (if hit then u else 0) (cantorRight p) 0
        (if hit then 0 else u) (cantorLeft w)) := by
  intro u hit
  let q := cantorRight p
  have read := read_block (i := 2249) (r := 5) (by decide +kernel)
    (fun x y z v => ⟨w,z,t,x,0,v,h,y⟩)
    (by intro; constructor <;> intros <;> rfl) (by intros; rfl) (by intros; rfl) p d
  have push := push_block (i := 2259) (by decide +kernel) w t q 0 u h
  have copy := copy_block (i := 2267) (r := 5) (by decide +kernel)
    (fun x y z => ⟨cantor t w,0,y,q,0,x,h,z⟩) (by constructor <;> intros <;> rfl) u 0
  rw [zero_add] at copy
  have imp := imp_block (i := 2272) (by decide +kernel) (cantor t w) u q 0 u h
  simp only [cantorLeft_pair, cantorRight_pair] at imp
  have move := move_block (i := 2291) (r := 2) (s := 7) (by decide +kernel)
    (fun x y => ⟨w,0,x,q,0,u,h,y⟩)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (cI t u) 0
  rw [zero_add] at move
  have test := compare_block (i := 2293) (dead := 2304) (diff := 2305) (by decide +kernel)
    w 0 q 0 u h (cI t u)
  refine (read.trans (push.trans (copy.trans (imp.trans (move.trans test))))).trans ?_
  unfold hit
  split
  · have extract (x y : V) : Walk 2301 (clean w 0 q 0 x y) 2305 (clean w 0 q 0 0 (y+x)) := by
      have k : decAt 2301 5 2303 2305 := by decide +kernel
      have l : incAt 2303 6 2301 := by decide +kernel
      induction x using OpenTuring.ArithmeticModel.induction generalizing y with
      | defined => model_loop
      | zero => simp only [add_zero]; exact Walk.zero k _ rfl
      | succ x ih =>
        rw [← add_assoc y x 1, add_right_comm y x 1]
        exact (Walk.dec k _ x rfl).trans ((Walk.inc l _).trans (ih _))
    have endRun := extract u 0
    rw [zero_add] at endRun
    exact endRun.trans (shift _ _ _ _ _)
  · exact shift _ _ _ _ _

end
end ZF155.Model
