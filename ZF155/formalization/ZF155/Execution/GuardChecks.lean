module
public import ZF155.Execution.Blocks
public import OpenTuring.Calculus.GuardedHull.Emitter.Guard
public import OpenTuring.Calculus.GuardedHull.Transfer

@[expose] public section
namespace ZF155.GuardChecks
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal OpenTuring.ArithmeticModel
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open OpenTuring.RegisterMachine.Blocks
open scoped OpenTuring.RegisterMachine.Blocks.Eight
open OpenTuring.Calculus.GuardedHull OpenTuring.Calculus.GuardedHull.Emitter
variable (E : Eight.Execution program V)
noncomputable section

open scoped Classical
set_option maxHeartbeats 1000000

theorem depth_guard (w u v t p a d : V) :
    E.run 2194 (clean (cantor u (cantor v w)) t p a d 0) 2249
      (if d = t+a then clean w (cI v (cI u 0)) p 0 a 0
       else clean (cantor u (cantor v w)) 0 p 0 a 0) := by
  let z := cantor u (cantor v w)
  have move := Eight.move_block E (i := 2194) (r := 5) (s := 6) (by decide +kernel)
    (fun x y => ⟨z,0,t,p,a,x,y,0⟩)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) d 0
  rw [zero_add] at move
  have start (x y f : V) : E.run 2196 ⟨z,0,y,p,x,0,d,f⟩ 2199 ⟨z,0,y+x,p,0,0,d,f+x⟩ := by
    have k : decAt 2196 4 2197 2199 := by decide +kernel
    have l : incAt 2197 2 2198 := by decide +kernel
    have m : incAt 2198 7 2196 := by decide +kernel
    induction x using E.induction generalizing y f with
    | defined =>
      rename_i df
      repeat' apply Language.Definable.all
      apply df <;> unfold z <;> defined_frame
    | zero => simp only [add_zero]; exact E.zero k _ rfl
    | succ x ih =>
      rw [← add_assoc y x 1, add_right_comm y x 1, ← add_assoc f x 1, add_right_comm f x 1]
      exact (E.dec k _ x rfl).trans ((E.inc l _).trans ((E.inc m _).trans (ih _ _)))
  have push := start a t 0
  have restore := Eight.move_block E (i := 2199) (r := 7) (s := 5) (by decide +kernel)
    (fun x y => ⟨z,0,t+a,p,0,y,d,x⟩)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) a 0
  rw [zero_add] at push restore
  have run := move.trans (push.trans (restore.trans
    (guard_block E (i := 2201) (dead := 2238) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel) w u v (t+a) p 0 a d)))
  exact run

/-- Entries in pop order. Congruence and distribution always survive. -/
def entries (a d h : V) : List V :=
  (if a ≠ d ∧ a ≠ h then [gate a d h,vacuity a d h] else []) ++
    [congruence a d h,distribution a d h]

open OpenTuring.Calculus.GuardedHull (left_lt right_lt)

def survivors (a d h : V) : List V :=
  let v := vacuity a d h
  let g := gate a d h
  let u := congruence a d h
  let r := distribution a d h
  if h = a then (if d = cI v (cI g 0)+a then [] else [u,r])
  else (if d = 0+a then [u,r] else [g,v,u,r])

/-- The second comparison cannot delete the last two entries on a
first-guard match. Its right hand side already strictly contains d. -/
theorem survivors_eq (a d h : V) : survivors a d h =
    entries a d h := by
  have bigger : d < cI (vacuity a d h) (cI (gate a d h) 0) + a := by
    calc
      d < cI d h := left_lt _ _
      _ < cI d h + 1 := by simp
      _ < cM d h := by unfold cM; simp
      _ < cI a (cM d h) := right_lt _ _
      _ < vacuity a d h := left_lt _ _
      _ < cI (vacuity a d h) (cI (gate a d h) 0) := left_lt _ _
      _ ≤ _ := by simp
  simp only [survivors,entries, ite_eq_right bigger.ne,zero_add]
  by_cases e : h = a
  · rw [ite_eq_left e, ite_eq_right (fun h => h.2 e.symm)]
    rfl
  · rw [ite_eq_right e]
    by_cases eq : d = a
    · rw [ite_eq_left eq,ite_eq_right (fun h => h.1 eq.symm)]
      rfl
    · rw [ite_eq_right eq,ite_eq_left (And.intro (Ne.symm eq) (Ne.symm e))]
      rfl

theorem both_guards (w p a d h : V) :
    let v := vacuity a d h
    let g := gate a d h
    let u := congruence a d h
    let r := distribution a d h
    ∃ x, E.run 2141 (clean (cantor g (cantor v (cantor u (cantor r w)))) 0 p a d h)
      2249 (clean ((entries a d h).foldr cantor w) x p 0 a 0) := by
  intro v g u r
  let z := cantor u (cantor r w)
  let b := cantor g (cantor v z)
  have copy := Eight.copy_block E (i := 2141) (r := 4) (by decide +kernel)
    (fun x y f => ⟨b,0,y,p,x,d,h,f⟩) (by constructor <;> intros <;> rfl) a 0
  rw [zero_add] at copy
  have run := copy.trans (guard_block E (i := 2146) (dead := 2183)
    (by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel) z g v a p a d h)
  rw [← survivors_eq]
  simp only [survivors]
  split at run
  · rename_i e
    rw [ite_eq_left e]
    have rest := depth_guard E w u r (cI v (cI g 0)) p a d
    split at rest
    · rw [ite_eq_left (by assumption)]; exact ⟨_,run.trans rest⟩
    · rw [ite_eq_right (by assumption)]; exact ⟨_,run.trans rest⟩
  · rename_i e
    rw [ite_eq_right e]
    have rest := depth_guard E z g v 0 p a d
    split at rest
    · rw [ite_eq_left (by assumption)]; exact ⟨_,run.trans rest⟩
    · rw [ite_eq_right (by assumption)]; exact ⟨_,run.trans rest⟩

end

end ZF155.GuardChecks
