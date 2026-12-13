module
import OpenTuring.Search.ModelScheduler

open OpenTuring.Arithmetic.InternalTrace (Chain)

set_option warningAsError true in
assert_not_imported OpenTuring.Calculus.RelationEquations.Guarded.Signature OpenTuring.Theory.I3.NamedModels

namespace ModelSchedulerConsumer

open OpenTuring.Search.ModelScheduler
open OpenTuring.Arithmetic.InternalTrace (Chain)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private def stateCode (_ pending _ _ : M) : M := pending
private def normal (_ _ : M) : Prop := False
private def stops (_ _ : M) : Prop := True
private def trial (old proposal : M) : Prop := old = 7 ∧ proposal = 11
private def inputMatches (_ old proposal _ : M) : Prop := trial old proposal

-- The theorem works in any PA model, with endpoints chosen by the caller.
example : Terminates (M := M) normal stops (stateCode 0 0 0 0) := by
  have coding : 𝚺ᴬ₁-Function₄ (stateCode (M := M)) := by unfold stateCode; definability
  have continues : 𝚺ᴬ₁-Relation (normal (M := M)) := by unfold normal; definability
  have stopped : 𝚺ᴬ₁-Relation (stops (M := M)) := by unfold stops; definability
  have identity : 𝚺ᴬ₁-Function₁ (id : M → M) := by unfold id; definability
  have total : Total (M := M) stateCode normal stops := fun _ _ _ _ => Or.inl ⟨0, trivial⟩
  have exactTrial : Exact stateCode normal stops (7 : M) 11 inputMatches := by
    intro n p g t input old proposal residual matched ready incumbent
    exact ⟨0, by simp [inputMatches,trial] at matched; simp [matched.2,stops]⟩
  have encode : Encodes (id : M → M) trial inputMatches := fun edge _ => ⟨0,edge⟩
  have chain : Chain trial (1 : M) 7 11 := Chain.single ⟨rfl,rfl⟩
  exact terminates_of_trial_chain coding continues stopped identity total exactTrial encode
    (by exact_mod_cast (show (7 : Nat) ≠ 11 by decide)) rfl rfl chain

end ModelSchedulerConsumer
