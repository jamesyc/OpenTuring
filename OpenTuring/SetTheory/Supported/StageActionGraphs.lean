module
public import OpenTuring.SetTheory.Supported.SupportedActions
public import OpenTuring.SetTheory.Actions.Represented

/-! The actual represented permutation graph on a supported stage. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

def stageActionDef : SetTheorySemisentence 4 :=
  f“out objects families graph. ∀ p, p ∈ out ↔ ∃ object ∈ objects, ∃ target,
    !preobjectActDef target families graph object ∧ p = !kpair.dfn object target”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def stageAction (objects families graph : V) : V :=
  parameterGraph (preobjectAct families) (preobjectAct_defined families) objects graph

theorem stageAction_entry {objects families graph object target : V} :
    (⟨object, target⟩ₖ : V) ∈ stageAction objects families graph ↔
      object ∈ objects ∧ target = preobjectAct families graph object := parameterGraph_apply ..

theorem stageAction_defines : ℒₛₑₜ-function₃[V] (stageAction : V → V → V → V) via stageActionDef :=
  .mk fun v => by
    change stageActionDef.Evalb v ↔ v 0 = stageAction (v 1) (v 2) (v 3)
    rw [mem_ext_iff]
    simp [stageActionDef, preobjectAct_defines.iff, kpair.defined.iff,
      stageAction, mem_parameterGraph]

theorem stageAction_permutation {order : DefinableGlobalWellOrder V}
    {outer pool types books decoders height families graph : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool)
    (outerClosed : ClosedPool order outer) (poolInOuter : pool ∈ outer) (heightInOuter : height ∈ outer)
    (earlier : ∀ beta ∈ height, beta ≠ 0 → value types beta ∈ outer)
    (laws : LowerActionLaws pool types books height families)
    (compatible : ∀ graph ∈ automorphisms pool books height,
      AlternatesCompatible pool types books decoders height (value families graph))
    (graphIn : graph ∈ automorphisms pool books height) :
    Permutation (stageObjects outer pool types books decoders height families)
      (stageAction (stageObjects outer pool types books decoders height families) families graph) :=
  (stage_groupAction closed heightIn outerClosed poolInOuter heightInOuter earlier laws compatible).permutationGraph
    (automorphism_family closed heightIn books) (preobjectAct_defined families) graphIn

end OpenTuring.SetTheory.Supported
