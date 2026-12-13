module
public import ZF155.Execution.ModelTrial
public import ZF155.Execution.GuardChecks
public import ZF155.Execution.Emission
public import ZF155.Execution.ModelRead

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

/-- A full stack, including the entry cached in H. -/
def loaded (stack t p d : V) :=
  clean (cantorRight stack) t p 0 d (cantorLeft stack)

theorem loaded_pair (w t p d h : V) :
    loaded (cantor h w) t p d = clean w t p 0 d h := by
  rw [loaded, cantorLeft_pair, cantorRight_pair]

theorem zero_ne_imp (x y : V) : 0 ≠ cI x y := by
  unfold cI
  exact ne_of_lt (lt_of_lt_of_le (by simp : (0:V) < 4) (by simp))

theorem failed (w t p d : V) :
    Walk 2249 (clean w t p 0 d 0) 20
      (loaded w 0 (cantorRight p) (d+cantorLeft p)) := by
  simpa only [loaded,ite_eq_right (zero_ne_imp _ _)] using apply_rule w t p d 0

export ZF155.GuardChecks (entries)

def emitted (w t a b c d h : V) :=
  (entries a b c).foldr cantor (cantor (cAxA7 a b c d) (cantor (cQ d h) (cantor t w)))

set_option maxHeartbeats 700000 in
theorem axioms (w t p a d h : V) :
    let b := d + cantorLeft p
    let c := h + cantorLeft (cantorRight p)
    let q := cantorRight (cantorRight p)
    Walk 43 (clean w t p a d h) 20
      (loaded (emitted w t a b c d h) 0 (cantorRight q) (a+cantorLeft q)) := by
  intro b c q
  let y := cantor (cQ d h) (cantor t w)
  let z := cantor (cAxA7 a b c d) y
  obtain ⟨x,last⟩ := GuardChecks.both_guards
    (OpenTuring.RegisterMachine.Blocks.Eight.Arithmetic.execution program) z q a b c
  have run : Walk 43 (clean w t p a d h) 2141 _ :=
    Emitter.emit (OpenTuring.RegisterMachine.Blocks.Eight.Arithmetic.execution program) w t p a d h
  refine run.trans ?_
  exact fun stop => last (failed _ x q a stop)

private theorem grows_aux (xs : List V) (w y z p d : V)
    (run : ¬ Stops 20 (loaded (xs.foldr cantor (cantor z (cantor y w))) 0 p d)) :
    Dispatch.Grows w p := by
  cases xs with
  | nil =>
    rw [List.foldr_nil,loaded_pair] at run
    exact ⟨[],y,0,d,z,run⟩
  | cons x xs =>
    rw [List.foldr_cons,loaded_pair] at run
    refine ⟨xs ++ [z], y, 0, d, x, ?_⟩
    rw [List.foldr_append,List.foldr_cons,List.foldr_nil]
    exact run

theorem grows (w t p a d h : V) (run : ¬ Stops 43 (clean w t p a d h)) :
    Dispatch.Grows (cantor t w) (cantorRight (cantorRight (cantorRight p))) :=
  grows_aux _ _ _ _ _ _ (mt (axioms w t p a d h) run)

/-- The unconditional restart reads the incremented trial from the saved
counter. Its first AX pushes the new bottom marker. -/
theorem blocks : Dispatch.Blocks V where
  restart t p d k bound run := by
    have start := restart t p 0 d k
    rw [zero_add] at start
    have read := read_block (i := 31) (r := 4) (by decide +kernel)
      (fun x y z v => ⟨0,z,k+1,x,v,d+k,0,y⟩)
      (by intro; constructor <;> intros <;> rfl) (by intros; rfl) (by intros; rfl) (p+k) k
    obtain ⟨a,e⟩ := two_more (le_trans bound (by simp : k ≤ k+cantorLeft (p+k)))
    rw [e] at read
    exact grows _ _ _ a _ _ (mt (start.trans (read.trans (ax_branch _ _ _ a _ _))) run)
  emit w t p d h nz bound no := by
    have run := dispatch w t p d h nz
    obtain ⟨a,e⟩ := two_more bound
    rw [e] at run
    obtain ⟨xs,u,t',d',h',avoid⟩ := grows _ _ _ a _ _
      (mt (run.trans (ax_branch _ _ _ a _ _)) no)
    refine ⟨xs ++ [u],t,t',d',h',?_⟩
    rw [List.foldr_append,List.foldr_cons,List.foldr_nil]
    exact avoid
  consume w t p d h nz bound no := by
    have run := dispatch w t p d h nz
    have first : decAt 41 4 42 2305 := by decide +kernel
    have second : decAt 42 4 43 2249 := by decide +kernel
    rcases zero_or_succ (cantorLeft p) with e | ⟨x,e⟩
    · rw [e] at run
      have next := run.trans ((Walk.zero first _ rfl).trans (shift _ _ _ _ _))
      exact ⟨_,_,_,le_rfl,mt next no⟩
    rw [e, ← one_add_one_eq_two] at bound
    have small : x < 1 := succ_le_iff_lt.mp (le_iff_lt_succ.mpr bound)
    have zero : x = 0 := le_antisymm (le_iff_lt_succ.mpr (by simpa using small : x < 0+1)) (by simp)
    subst x
    rw [e] at run
    have next := run.trans ((Walk.dec first _ 0 rfl).trans
      ((Walk.zero second _ rfl).trans (apply_rule _ _ _ _ _)))
    exact ⟨_,_,_,cantorRight_le _,mt next no⟩

end
end ZF155.Model
