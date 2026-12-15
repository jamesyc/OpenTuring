module
public import OpenTuring.SetTheory.Supported.StageActionGraphs
public import OpenTuring.SetTheory.Graphs.FunctionGraphValues

/-! Every supported stage has a represented family of its permutation
graphs. The lookup laws used at later stages are derived here. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

def stageActionsDef : SetTheorySemisentence 6 :=
  f“out pool books height objects families. ∃ autos, !automorphismsDef autos pool books height ∧
    ∀ p, p ∈ out ↔ ∃ graph ∈ autos, ∃ target,
      !stageActionDef target objects families graph ∧ p = !kpair.dfn graph target”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem stageAction_defined (objects families : V) : ℒₛₑₜ-function₁[V] (stageAction objects families) :=
  Language.DefinableFunction₃.comp (F := stageAction) (hF := stageAction_defines.to_definable)
    (Language.DefinableFunction.const objects) (Language.DefinableFunction.const families)
    (Language.DefinableFunction.projection 0)

noncomputable def stageActions (pool books height objects families : V) : V :=
  functionGraphOver (automorphisms pool books height) (stageAction objects families)
    (stageAction_defined objects families)

theorem stageActions_value {pool books height objects families graph : V}
    (graphIn : graph ∈ automorphisms pool books height) :
    value (stageActions pool books height objects families) graph = stageAction objects families graph :=
  functionGraphOver_value _ _ _ graphIn

theorem stageActions_defines :
    ℒₛₑₜ-function₅[V] (stageActions : V → V → V → V → V → V) via stageActionsDef :=
  .mk fun v => by
    change stageActionsDef.Evalb v ↔ v 0 = stageActions (v 1) (v 2) (v 3) (v 4) (v 5)
    rw [mem_ext_iff]
    simp [stageActionsDef, automorphisms_defines.iff, stageAction_defines.iff,
      kpair.defined.iff, stageActions, mem_functionGraphOver]

/-- The laws refer to actual internal graph lookup, so later stages can
compose these representations without quantifying over external actions. -/
structure StageActionLaws (pool books height objects actions : V) : Prop where
  permutations : ∀ graph ∈ automorphisms pool books height, Permutation objects (value actions graph)
  identity : value actions (SetTheory.identity (tokens pool height)) = SetTheory.identity objects
  compose : ∀ first ∈ automorphisms pool books height, ∀ second ∈ automorphisms pool books height,
    value actions (SetTheory.compose first second) = SetTheory.compose (value actions first) (value actions second)

theorem stageActions_laws {order : DefinableGlobalWellOrder V}
    {outer pool types books decoders height families : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool)
    (outerClosed : ClosedPool order outer) (poolInOuter : pool ∈ outer) (heightInOuter : height ∈ outer)
    (earlier : ∀ beta ∈ height, beta ≠ 0 → value types beta ∈ outer)
    (laws : LowerActionLaws pool types books height families)
    (compatible : ∀ graph ∈ automorphisms pool books height,
      AlternatesCompatible pool types books decoders height (value families graph)) :
    StageActionLaws pool books height (stageObjects outer pool types books decoders height families)
      (stageActions pool books height (stageObjects outer pool types books decoders height families) families) := by
  have group := automorphism_family closed heightIn books
  have action := stage_groupAction closed heightIn outerClosed poolInOuter heightInOuter earlier laws compatible
  refine ⟨?_, ?_, ?_⟩
  · intro graph graphIn
    rw [stageActions_value graphIn]
    exact action.permutationGraph group (preobjectAct_defined families) graphIn
  · rw [stageActions_value group.identity_mem]
    exact action.graph_identity group (preobjectAct_defined families)
  · intro first firstIn second secondIn
    rw [stageActions_value (group.compose_mem first firstIn second secondIn),
      stageActions_value firstIn, stageActions_value secondIn]
    exact action.graph_compose group (preobjectAct_defined families) firstIn secondIn

end OpenTuring.SetTheory.Supported
