module
public import OpenTuring.SetTheory.Graphs.FunctionGraphValues

/-! Replacement with a uniformly varying represented source set and
function parameter. -/
@[expose] public section
namespace OpenTuring.SetTheory.Graphs
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def contextImage (source : V → V) (function : V → V → V)
    (defined : ℒₛₑₜ-function₂[V] function) (context : V) : V :=
  repl (function context)
    (Language.DefinableFunction₂.comp (hF := defined)
      (Language.DefinableFunction.const context) (Language.DefinableFunction.projection 0)) (source context)

theorem mem_contextImage (source : V → V) (function : V → V → V)
    (defined : ℒₛₑₜ-function₂[V] function) (context point : V) :
    point ∈ contextImage source function defined context ↔ ∃ argument ∈ source context, point = function context argument :=
  repl_spec _

theorem contextImage_defined {source : V → V} {function : V → V → V}
    (sourceDefined : ℒₛₑₜ-function₁[V] source) (functionDefined : ℒₛₑₜ-function₂[V] function) :
    ℒₛₑₜ-function₁[V] (contextImage source function functionDefined) := by
  let _ := sourceDefined
  let _ := functionDefined
  have reads : ℒₛₑₜ-relation[V] (fun output context : V =>
      ∀ point, point ∈ output ↔ ∃ argument ∈ source context, point = function context argument) := by definability
  exact reads.of_iff fun v => by
    change v 0 = contextImage source function functionDefined (v 1) ↔ _
    rw [mem_ext_iff]
    simp only [mem_contextImage]

end OpenTuring.SetTheory.Graphs
