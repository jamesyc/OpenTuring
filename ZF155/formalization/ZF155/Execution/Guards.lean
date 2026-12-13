module
public import ZF155.Execution.Emission
public import ZF155.Execution.GuardChecks
public import OpenTuring.Calculus.GuardedHull.Standard
public import OpenTuring.Calculus.GuardedHull.Semantics.Hull

@[expose] public section
open OpenTuring.Calculus.GuardedHull.Native
namespace ZF155
open OpenTuring.Encoding.Pairing.Cantor OpenTuring.Calculus.CGB2

/-- The last stack element is a trial number. Every entry above it is valid. -/
inductive Stack (I : Interpretation) (k : Nat) : Nat → Nat → Prop
  | base : Stack I k 1 (pair k 0)
  | push {n w x : Nat} : Valid I x → Stack I k n w → Stack I k (n+1) (pair x w)

variable {I : Interpretation}

theorem Stack.ne_zero {k n w : Nat} (sw : Stack I k n w) (lower : 2 ≤ k) : w ≠ 0 := by
  induction sw with
  | base => have := left_le k 0; omega
  | push _ _ ih => exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero ih) (right_le _ _))

theorem Stack.positive {k n w : Nat} (sw : Stack I k n w) : 0 < n := by
  cases sw <;> omega

variable {k n : Nat}
open OpenTuring.Calculus.GuardedHull (native_distribution native_congruence native_vacuity native_gate)

theorem both_guards (w p a d h : Nat) (bottom : Stack I k n w) :
    let v := vacuity a d h
    let g := gate a d h
    let u := congruence a d h
    let r := distribution a d h
    ∃ out x m, Walk 2141 (clean (pair g (pair v (pair u (pair r w)))) 0 p a d h)
      2249 (clean out x p 0 a 0) ∧ Stack I k (m+n) out := by
  intro v g u r
  let z := pair u (pair r w)
  have sz : Stack I k (n+2) z := .push (.congruence a d h) (.push (.distribution a d h) bottom)
  obtain ⟨x,run⟩ := GuardChecks.both_guards
    (OpenTuring.RegisterMachine.Blocks.Eight.Native.execution program) w p a d h
  simp only [native_run, GuardChecks.entries, native_gate, native_vacuity,
    native_distribution, native_congruence] at run
  split at run
  · rename_i ok
    simp only [List.cons_append,List.nil_append,List.foldr_cons,List.foldr_nil,
      OpenTuring.Internal.cantor_nat] at run
    refine ⟨_,_,4,run,?_⟩
    rw [show 4+n = n+2+2 by omega]
    exact .push (.gate ok.1 ok.2) (.push (.vacuity ok.1 ok.2) sz)
  · simp only [List.nil_append,List.foldr_cons,List.foldr_nil,OpenTuring.Internal.cantor_nat] at run
    exact ⟨_,_,2,run,by rw [Nat.add_comm]; exact sz⟩

end ZF155
