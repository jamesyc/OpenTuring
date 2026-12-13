module
public import ZF159.Search.Dispatch
public import OpenTuring.RegisterMachine.Blocks.Arithmetic
public import OpenTuring.Search.StackWords

@[expose] public section
namespace ZF159.Model
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal OpenTuring.ArithmeticModel
open OpenTuring.RegisterMachine OpenTuring.RegisterMachine.Blocks.Eight
open OpenTuring.Calculus.GuardedHull
open OpenTuring.Arithmetic.NativePA OpenTuring.RegisterMachine.ModelTransfer
open OpenTuring.ClassicalProof.Arithmetic.Internal
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : OpenTuring.ClassicalProof.Arithmetic.PAModel V := model
noncomputable section
open scoped Classical

export OpenTuring.Search.StackWords (skipWord pushed nonzero_top stack stack_ne shifts)

abbrev stops (f : Frame V) := Arithmetic.Stops program 18 f.bank
abbrev Walk (f g : Frame V) := stops g → stops f
private abbrev execution := Arithmetic.execution (V := V) program

def mpWord (x p : V) := cantor 1 (cantor x p)
def axWord (a x y r : V) := cantor (a+1+1) (cantor x (cantor y r))
def resetWord (p : V) := axWord 0 1 1 p

private theorem stop (f : Bank V) : Arithmetic.Stops program 7 f :=
  arithRMHalts_refl pam_models_PA program _ (show program (index 7) = .halt by decide +kernel)

theorem skip (w t p d h : V) (nz : w ≠ 0) :
    Walk ⟨w,t,skipWord p,d,h⟩ ⟨cantorRight w,h,p,d,cantorLeft w⟩ := by
  let f : Frame V := ⟨w,t,p,d,h⟩
  have start := f.packed_tag execution 0 nz
  by_cases hit : t+h = 1
  · exact fun _ => start (f.shift_stop execution hit (stop _))
  · exact start.trans (f.shift_run execution hit)

theorem detect (w t p d h : V) (nz : w ≠ 0) (hit : t+h = 1) :
    stops ⟨w,t,skipWord p,d,h⟩ := by
  let f : Frame V := ⟨w,t,p,d,h⟩
  exact f.packed_tag execution 0 nz (f.shift_stop execution hit (stop _))


theorem mp_run (w t p d h x : V) (nz : w ≠ 0) :
    let q := d+x
    Walk ⟨w,t,mpWord x p,d,h⟩ (if h = cI t q then ⟨cantor 0 w,0,p,q,q⟩
      else ⟨cantorRight w,0,p,q,cantorLeft w⟩) := by
  intro q
  let f : Frame V := ⟨w,t,cantor x p,d,h⟩
  have start := f.packed_tag execution 1 nz
  have result := f.detach_run execution
  unfold Frame.detachNext at result
  dsimp only [f, Frame.stack, Frame.top, Frame.cursor, Frame.depth, Frame.hypothesis] at result
  simp only [cantorLeft_pair, cantorRight_pair] at result
  by_cases hit : h = cI t q
  · rw [ite_eq_left hit] at result ⊢
    exact start.trans result
  · rw [ite_eq_right hit] at result ⊢
    exact start.trans result

theorem axiom_run (w t r u v a x y : V) (nz : w ≠ 0) :
    let f : Frame V := ⟨w,t,cantor x (cantor y r),u,v⟩
    Walk ⟨w,t,axWord a x y r,u,v⟩ (f.axiomNext a) :=
  by
    intro f
    exact (f.packed_tag execution (a+1+1) nz).trans (f.axiom_run execution a)

def resetEntries (d h : V) : List V :=
  [bundled 0 (d+1) (h+1), distribution 0 (d+1) (h+1), cAxA7 0 (d+1) (h+1) d, cQ d h]

theorem reset (w t p d h : V) (nz : w ≠ 0) :
    Walk ⟨w,t,resetWord p,d,h⟩ ⟨stack (resetEntries d h) (cantor t w),0,p,0,0⟩ := by
  have run := axiom_run w t p d h 0 1 1 nz
  simpa [Frame.axiomNext, resetEntries, stack, resetWord] using run

private def observed (w t p d : V) : Prop :=
  stops ⟨cantorRight w,t,p,d,cantorLeft w⟩

private theorem canSkip : OpenTuring.Search.StackWords.CanSkip (observed (V := V)) := by
  intro w t p d h nz
  unfold observed
  rw [cantorRight_pair, cantorLeft_pair]
  exact skip w t p d h nz

/-- Pop a fixed prefix, leaving the selected formula in H. -/
theorem select (xs : List V) (w t p d h : V) (nz : w ≠ 0) :
    ∃ u, Walk ⟨stack xs (cantor h w),t,shifts (xs.length+1) p,d,0⟩ ⟨w,u,p,d,h⟩ := by
  obtain ⟨u,run⟩ := OpenTuring.Search.StackWords.select canSkip (0::xs) w t p d h nz
  exact ⟨u,by simpa only [observed, stack, List.length_cons, List.foldr_cons, cantorRight_pair,
    cantorLeft_pair] using run⟩

theorem pop_saved (w t p d h z : V) (nz : w ≠ 0) :
    Walk ⟨cantor z w,t,resetWord (shifts 6 p),d,h⟩ ⟨w,t,p,0,z⟩ := by
  have left := reset (cantor z w) t (shifts 6 p) d h (pushed nz z)
  obtain ⟨u,run⟩ := select (resetEntries d h) (cantor z w) 0 (skipWord p) 0 t (pushed nz z)
  have rest := skip (cantor z w) u p 0 t (pushed nz z)
  rw [cantorRight_pair, cantorLeft_pair] at rest
  exact fun stop => left (run (rest stop))

theorem q_ne_imp (d h t x : V) : cQ d h ≠ cI t x := by
  intro e
  have rem := congrArg (fun n : V => n % 4) e
  simp only [cQ, cI, add_assoc, mod_mul_add' _ _ (by simp : (0:V) < 4),
    mod_add_remove_left (by simp : (0:V) < 4), mod_eq_self_of_lt (by simp : (1:V) < 4),
    mod_self] at rem
  exact _root_.one_ne_zero rem

def setWord (x p : V) := resetWord (shifts 4 (mpWord x p))

theorem set_depth (w t p d h x : V) (nz : w ≠ 0) :
    Walk ⟨w,t,setWord x p,d,h⟩ ⟨w,0,p,x,t⟩ := by
  have prep := reset w t (shifts 4 (mpWord x p)) d h nz
  let suffix := cantor t w
  let q := cQ d h
  let xs := [bundled 0 (d+1) (h+1), distribution 0 (d+1) (h+1), cAxA7 0 (d+1) (h+1) d]
  obtain ⟨u,steps⟩ := select xs suffix 0 (mpWord x p) 0 q (pushed nz t)
  have run := mp_run suffix u p 0 q x (pushed nz t)
  simp only [q, suffix, zero_add, ite_eq_right (q_ne_imp d h u x), cantorRight_pair, cantorLeft_pair] at run
  exact fun stopsOut => prep (steps (run stopsOut))

theorem use_quantifier (w p d h : V) (nz : w ≠ 0) :
    Walk ⟨w,0,resetWord (shifts 5 p),d,h⟩ ⟨w,cQ d h,p,0,0⟩ := by
  have prep := reset w 0 (shifts 5 p) d h nz
  let xs := [bundled 0 (d+1) (h+1), distribution 0 (d+1) (h+1), cAxA7 0 (d+1) (h+1) d]
  obtain ⟨u,steps⟩ := select xs (cantor 0 w) 0 (skipWord p) 0 (cQ d h) (pushed nz 0)
  have run := skip (cantor 0 w) u p 0 (cQ d h) (pushed nz 0)
  rw [cantorRight_pair, cantorLeft_pair] at run
  exact fun stopsOut => prep (steps (run stopsOut))

def saveWord (p : V) := resetWord (shifts 4 (setWord 0 (setWord 0 p)))

theorem save_top (w t p : V) (nz : w ≠ 0) :
    Walk ⟨w,t,saveWord p,0,0⟩ ⟨cantor t w,0,p,0,0⟩ := by
  have prep := reset w t (shifts 4 (setWord 0 (setWord 0 p))) 0 0 nz
  let xs : List V := [bundled 0 (0+1) (0+1), distribution 0 (0+1) (0+1), cAxA7 0 (0+1) (0+1) 0]
  obtain ⟨u,steps⟩ := select xs (cantor t w) 0 (setWord 0 (setWord 0 p)) 0 (cQ 0 0) (pushed nz t)
  have first := set_depth (cantor t w) u (setWord 0 p) 0 (cQ 0 0) 0 (pushed nz t)
  have second := set_depth (cantor t w) 0 p 0 u 0 (pushed nz t)
  exact fun h => prep (steps (first (second h)))

end
end ZF159.Model
