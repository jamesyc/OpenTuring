module
public import OpenTuring.SetTheory.Recursion.FoundationFunctionHistory
public import OpenTuring.SetTheory.Graphs.DefinableGraphs

/-! Uniform definability of ordinal recursion with a represented parameter.
The update has one parameter and the entire earlier history as arguments.
All histories and ordinal lengths belong to the host model. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.SetTheory.Replacement
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

variable (update : V → V → V) (defined : ℒₛₑₜ-function₂[V] update)

noncomputable def parameterRec (parameter index : V) : V :=
  transfiniteRec (update parameter) (parameter_function_definable update defined parameter) index

include defined in
theorem parameterAttempt_defined : ℒₛₑₜ-relation[V]
    (fun parameter history => IsAttempt (update parameter) history) := by
  let _ := defined
  unfold IsAttempt
  definability

theorem parameterRec_graph (parameter index output : V) :
    output = parameterRec update defined parameter index ↔
      (IsOrdinal index → ∃ history, IsAttempt (update parameter) history ∧
        lh history = index ∧ output = update parameter history) ∧
      (¬IsOrdinal index → output = ∅) := by
  classical
  let unary := parameter_function_definable update defined parameter
  by_cases ordinal : IsOrdinal index
  · let stage : Ordinal V := ordinal.toOrdinal
    obtain ⟨history,attempt,length⟩ := attempt_function_exists (update parameter) unary stage
    have agrees : history = replAttemptOrEmpty (update parameter) unary stage :=
      IsAttempt.isAttempt_unique attempt (replAttemptOrEmpty_aux (update parameter) unary stage)
        length (lh_replAttemptOrEmpty_eq (update parameter) unary stage)
    have computes : parameterRec update defined parameter index = update parameter history := by
      rw [parameterRec,transfiniteRec,ite_eq_left ordinal]
      exact congrArg (update parameter) agrees.symm
    simp only [ordinal,true_implies,not_true,false_implies,and_true,computes]
    constructor
    · intro eq
      exact ⟨history,attempt,length,eq⟩
    · rintro ⟨other,otherAttempt,otherLength,eq⟩
      have same : other = history := IsAttempt.isAttempt_unique otherAttempt attempt otherLength length
      exact eq.trans (congrArg (update parameter) same)
  · simp [parameterRec,transfiniteRec,ordinal]

theorem parameterRec_defined : ℒₛₑₜ-function₂[V] (parameterRec update defined) := by
  let _ := defined
  let _ := parameterAttempt_defined update defined
  have encoded : ℒₛₑₜ-relation₃[V] (fun output parameter index =>
      (IsOrdinal index → ∃ history, IsAttempt (update parameter) history ∧
        lh history = index ∧ output = update parameter history) ∧
      (¬IsOrdinal index → output = ∅)) := by definability
  exact encoded.of_iff fun values => parameterRec_graph update defined (values 1) (values 2) (values 0)

theorem parameterRec_history (parameter : V) (index : Ordinal V) :
    ∃ history, Seq history ∧ lh history = (index : V) ∧
      (∀ earlier ∈ (index : V), znth history earlier = parameterRec update defined parameter earlier) ∧
      parameterRec update defined parameter index = update parameter history :=
  transfiniteRec_history (update parameter) (parameter_function_definable update defined parameter) index

end OpenTuring.SetTheory.Recursion
