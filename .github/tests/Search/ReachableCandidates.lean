module
import OpenTuring.Search.ReachableCandidates

open OpenTuring.Search.ModelScheduler
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

-- A run beginning at index seven can reach every later model index.
example (candidate : M) (later : 7 ≤ candidate) :
    ∃ state : M, state = candidate ∧ 7 ≤ state := by
  let reachable := fun (index _ state : M) => state = index
  let invariant := fun state : M => 7 ≤ state
  have atDef : 𝚺ᴬ₁-Relation₃ reachable := by unfold reachable; definability
  have invDef : 𝚺ᴬ₁-Predicate invariant := by unfold invariant; definability
  have advance : Advances reachable invariant := by
    intro index pending state here good
    refine ⟨0,nextIndex index pending,Arithmetic.zero_le _,rfl,?_⟩
    change state = index at here
    change 7 ≤ state at good
    rw [here] at good
    by_cases empty : pending = 0
    · exact good.trans (by simp [nextIndex,empty])
    · simpa [invariant,nextIndex,empty] using good
  exact reaches_candidate atDef invDef advance (initial := 7) rfl le_rfl later

#print axioms OpenTuring.Search.ModelScheduler.reaches_candidate
#print axioms OpenTuring.Search.ModelScheduler.not_halting_of_advances
