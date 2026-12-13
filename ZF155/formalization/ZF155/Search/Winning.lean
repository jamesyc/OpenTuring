module
public import ZF155.Search.Rules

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

open OpenTuring.Calculus

/-- The bundled calculus uses the same codes. Rebuild its protected axiom
from the three separate entries using ordered A7 and modus ponens. -/
theorem compile_bundled {p : V}
    (proof : Hilbert.Derives GuardedHull.AxiomAt cI cQ p) : Produces p :=
  GuardedHull.eliminate produces_defined rules proof

theorem finish (w : V) (nz : w ≠ 0) : Stops 20 (clean w 1 (skipWord 0) 0 0 0) := by
  have r := dispatch w 1 (skipWord 0) 0 0 nz
  rw [skipWord,cantorRight_pair,cantorLeft_pair] at r
  have f : decAt 41 4 42 2305 := by decide +kernel
  have test := shift_check w 1 0 0 0
  rw [add_zero,ite_eq_left rfl] at test
  exact r ((Walk.zero f _ rfl) (test (eight _)))

/-- One AX clears T and D even with an unknown incoming trial. The
following move clears H. The retained stack still has a nonzero bottom. -/
theorem reset (w t p d h : V) (nz : w ≠ 0) :
    ∃ z : V, z ≠ 0 ∧ Walk 20 (clean w t (axWord 0 0 0 0 (moveWord p)) 0 d h)
      20 (clean z 0 p 0 0 0) := by
  let s := emitted w t 0 d h d h
  have pos : cantorRight s ≠ 0 := by
    unfold s emitted
    cases entries 0 d h with
    | nil =>
      rw [List.foldr_nil,cantorRight_pair]
      exact pushed (pushed nz _) _
    | cons x xs =>
      rw [List.foldr_cons,cantorRight_pair]
      exact stack_ne xs (pushed (pushed (pushed nz _) _) _)
  refine ⟨_,pos,?_⟩
  have run := ax w t (moveWord p) d h 0 0 0 0 nz
  simp only [add_zero] at run
  exact run.trans (move_top _ _ p _ pos)

/-- No input hypotheses on the other registers are needed. -/
theorem winning (proof : Produces (1 : V)) : ∃ x : V, Dispatch.Wins x := by
  obtain ⟨p,word⟩ := proof (skipWord 0)
  refine ⟨axWord 0 0 0 0 (moveWord p),?_⟩
  intro k n w t d h hk hn shape
  have nz := OpenTuring.Search.StackTrials.nonempty shape hk (lt_of_lt_of_le (by simp) hn)
  obtain ⟨z,pos,r⟩ := reset w t p d h nz
  exact r (word z pos (finish z pos))

end
end ZF155.Model
