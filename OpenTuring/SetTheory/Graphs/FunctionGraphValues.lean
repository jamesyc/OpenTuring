module
public import OpenTuring.SetTheory.Graphs.DefinableGraphs

/-! Functionality and exact lookup for Replacement graphs, without first
choosing an arbitrary codomain bound. -/
@[expose] public section

namespace OpenTuring.SetTheory.Graphs

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem functionGraphOver_isFunction (A : V) (F : V → V) (defined : ℒₛₑₜ-function₁[V] F) :
    IsFunction (functionGraphOver A F defined) := by
  apply IsFunction.of_mem (functionGraphOver_function A (repl F defined A) F defined ?_)
  intro source inside
  exact (repl_spec defined).mpr ⟨source, inside, rfl⟩

theorem functionGraphOver_value (A : V) (F : V → V) (defined : ℒₛₑₜ-function₁[V] F)
    {source : V} (inside : source ∈ A) : value (functionGraphOver A F defined) source = F source := by
  let _ := functionGraphOver_isFunction A F defined
  exact value_of_entry ((functionGraphOver_apply ..).mpr ⟨inside, rfl⟩)

theorem parameterGraph_isFunction (F : V → V → V) (defined : ℒₛₑₜ-function₂[V] F) (A parameter : V) :
    IsFunction (parameterGraph F defined A parameter) := by
  let unary := parameter_function_definable F defined parameter
  apply IsFunction.of_mem (parameterGraph_function F defined A (repl (F parameter) unary A) parameter ?_)
  intro source inside
  exact (repl_spec unary).mpr ⟨source, inside, rfl⟩

theorem parameterGraph_value (F : V → V → V) (defined : ℒₛₑₜ-function₂[V] F) (A parameter : V)
    {source : V} (inside : source ∈ A) : value (parameterGraph F defined A parameter) source = F parameter source := by
  let _ := parameterGraph_isFunction F defined A parameter
  exact value_of_entry ((parameterGraph_apply ..).mpr ⟨inside, rfl⟩)

end OpenTuring.SetTheory.Graphs
