module
public import ZF155.Execution.ModelWalk
public import OpenTuring.Search.Coverage.Stack

@[expose] public section
namespace ZF155.Dispatch
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Arithmetic.NativePA OpenTuring.Arithmetic.Model OpenTuring.RegisterMachine.ModelTransfer
open OpenTuring.Internal
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAModel V := model

open OpenTuring.Search OpenTuring.Search.StackTrials
open scoped OpenTuring.RegisterMachine.Blocks.Eight

def frame (w t p d h : V) := ZF155.Model.state 20 (clean w t p 0 d h)
def stops (w t p d h : V) := ZF155.Model.Stops 20 (clean w t p 0 d h)
abbrev Avoids := Coverage.Stack.Avoids (stops (V := V))
abbrev Grows := Coverage.Stack.Grows (stops (V := V))
abbrev Wins := Coverage.Stack.Wins (stops (V := V))
abbrev Blocks (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] :=
  Coverage.Stack.Blocks (stops (V := V))

theorem definable : ℒₒᵣ-relation₃ (Avoids (V := V)) := by
  let : ℒₒᵣ-relation₄ (Shape (V := V)) := shape_defined
  unfold Avoids Coverage.Stack.Avoids
  iterate 4 apply Language.Definable.exs
  apply Language.Definable.and
  · definability
  apply Language.Definable.not
  unfold stops
  apply ZF155.Model.defined
  defined_frame

theorem initial_avoids (run : ¬ ArithRMHalts (PAM V) program (ArithRMState.ofNat (PAM V) initial)) :
    Avoids (2 : V) 0 0 := by
  refine ⟨0,0,0,2,.inl ⟨rfl,rfl,rfl⟩,?_⟩
  have e : ArithRMState.ofNat (PAM V) ZF155.initial = frame 0 0 0 0 2 := by
    unfold ArithRMState.ofNat ZF155.initial frame ZF155.Model.state
    congr 1
    funext r
    apply PAM.ext
    rw [raw_ofNatA]
    revert r
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    repeat' constructor
  rw [e] at run
  exact run

theorem halts_of_word (blocks : Blocks V) {x : V} (wins : Wins x) :
    ArithRMHalts (PAM V) program (ArithRMState.ofNat (PAM V) initial) := by
  by_contra run
  exact Coverage.Stack.halt stops blocks definable wins (initial_avoids run)

end ZF155.Dispatch
