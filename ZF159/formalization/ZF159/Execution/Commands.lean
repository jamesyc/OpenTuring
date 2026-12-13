module
public import ZF159.Execution.Header
public import ZF159.Execution.Emission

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

set_option maxHeartbeats 1200000

theorem shift_test (w t p d h : V) :
    E.run 2264 (clean w t p 0 d h) (if t+h = 1 then 7 else 8) (clean w h p 0 d 0) := by
  have first := move_block E (i := 2264) (r := 2) (s := 7) (by decide +kernel)
    (fun x y => ⟨w,0,x,p,0,d,h,y⟩) (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) t 0
  have pair := move_double_block E (i := 2266) (r := 6) (s := 2) (t := 7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x y z => ⟨w,0,y,p,0,d,x,z⟩) (by constructor <;> intros <;> rfl) h 0 t
  have move := move_block E (i := 2269) (r := 7) (s := 6) (by decide +kernel)
    (fun x y => ⟨w,0,h,p,0,d,y,x⟩) (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (t+h) 0
  have bump : incAt program 2271 7 0 := by decide +kernel
  have one : E.run 2271 (clean w h p 0 d (t+h)) 0 ⟨w,0,h,p,0,d,t+h,1⟩ := by
    have inc := E.inc bump (clean w h p 0 d (t+h))
    change E.run 2271 (clean w h p 0 d (t+h)) 0 ⟨w,0,h,p,0,d,t+h,0+1⟩ at inc
    simpa only [zero_add] using inc
  rw [zero_add] at first pair move
  exact first.trans (pair.trans (move.trans (one.trans
    (shiftTest.run E (by decide +kernel) w 0 h p 0 d (t+h) 1))))

theorem shift_continue (w t p d h : V) (miss : t+h ≠ 1) :
    E.run 2264 (clean w t p 0 d h) 18
      (clean (cantorRight w) h p 0 d (cantorLeft w)) := by
  have test := shift_test E w t p d h
  rw [ite_eq_right miss] at test
  exact test.trans (pop E ..)

theorem accept (w t p d : V) :
    E.run 2238 (clean w t p 0 d 0) 18 (clean (cantor t w) 0 p 0 d d) := by
  let z := cantor t w
  have push := push_block E (i := 2238) (by decide +kernel) w t p 0 d 0
  have set := move_double_block E (i := 2246) (r := 5) (s := 2) (t := 7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun x y u => ⟨z,0,y,p,0,x,0,u⟩) (by constructor <;> intros <;> rfl) d 0 0
  have restore := move_block E (i := 2249) (r := 7) (s := 5) (by decide +kernel)
    (fun x y => ⟨z,0,d,p,0,y,0,x⟩) (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) d 0
  rw [zero_add] at set restore
  have next := push_block E (i := 2251) (by decide +kernel) z d p 0 d 0
  have az : decAt program 2259 4 2260 2262 := by decide +kernel
  have xz : decAt program 2262 7 2263 2264 := by decide +kernel
  have finish := shift_continue E (cantor d z) 0 p d 0 (by simp)
  rw [cantorLeft_pair, cantorRight_pair] at finish
  exact push.trans (set.trans (restore.trans (next.trans
    ((E.zero az _ rfl).trans ((E.zero xz _ rfl).trans finish)))))

theorem detach (w t p y d h : V) :
    let input := cantor 0 y + p
    let q := d + cantorLeft input
    let k := cantorRight input
    let hit := h = cI t q
    E.run 2187 ⟨w,y,t,p,0,d,h,0⟩ 18
      (if hit then clean (cantor 0 w) 0 k 0 q q
       else clean (cantorRight w) 0 k 0 q (cantorLeft w)) := by
  intro input q k hit
  have read := unpair_offset_block E (i := 2187) (r := 3) (by decide +kernel)
    (fun x a b => ⟨w,b,t,x,0,d,h,a⟩) (by constructor <;> intros <;> rfl) p 0 y
  have field := move_block E (i := 2195) (r := 7) (s := 5) (by decide +kernel)
    (fun x a => ⟨w,0,t,k,0,a,h,x⟩) (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (cantorLeft input) d
  have push := push_block E (i := 2197) (by decide +kernel) w t k 0 q h
  have copy := copy_block E (i := 2205) (r := 5) (by decide +kernel)
    (fun x a b => ⟨cantor t w,0,a,k,0,x,h,b⟩) (by constructor <;> intros <;> rfl) q 0
  have imp := imp_block E (i := 2210) (by decide +kernel) (cantor t w) q k 0 q h
  rw [zero_add] at copy
  simp only [cantorLeft_pair, cantorRight_pair] at imp
  have move := move_block E (i := 2229) (r := 2) (s := 7) (by decide +kernel)
    (fun x a => ⟨w,0,x,k,0,q,h,a⟩) (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (cI t q) 0
  rw [zero_add] at move
  have cmp := implicationTest.run E (by decide +kernel) w 0 0 k 0 q h (cI t q)
  change E.run 2231 ⟨w,0,0,k,0,q,h,cI t q⟩ (if hit then 2238 else 2264) _ at cmp
  refine read.trans (field.trans (push.trans (copy.trans (imp.trans (move.trans (cmp.trans ?_))))))
  split
  · exact accept E w 0 k q
  · exact shift_continue E w 0 k q 0 (by simp)

end ZF159
