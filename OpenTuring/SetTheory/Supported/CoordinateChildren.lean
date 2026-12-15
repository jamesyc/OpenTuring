module
public import OpenTuring.SetTheory.Supported.ColouredPaths
public import OpenTuring.SetTheory.Hulls.FiniteParentClosure

/-! The actual finite dependency system of a path structure.  Its
children are the represented coordinate tuple's range, and its finite
closure uses first-order induction in the host order. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Hulls

def colourSourceDef : SetTheorySemisentence 2 :=
  f“out token. out = !kpair.π₁.dfn (!kpair.π₁.dfn (!kpair.π₂.dfn (!kpair.π₁.dfn token)))”

def colourArgumentsDef : SetTheorySemisentence 2 :=
  f“out token. out = !kpair.π₂.dfn (!kpair.π₁.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn (!kpair.π₁.dfn token))))”

def pathTailDef : SetTheorySemisentence 2 :=
  f“out path. out = !sdiff.dfn path (!singleton.dfn (!sInter.dfn path))”

def coordinateChildrenDef : SetTheorySemisentence 5 :=
  f“out pool books level token.
    ((!colouredDef pool books level token ∧
       out = !range.dfn (!coordinateTupleDef pool (!colourSourceDef token)
         (!pathTailDef (!kpair.π₂.dfn token)) (!colourArgumentsDef token))) ∨
      (¬!colouredDef pool books level token ∧ !Pool.zeroDef out))”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem colourSource_defines : ℒₛₑₜ-function₁[V] (colourSource : V → V) via colourSourceDef :=
  .mk fun v => by
    simp [colourSourceDef, kpair.π₁.defined.iff, kpair.π₂.defined.iff,
      colourSource, Pool.reservoir, tokenVertex]

theorem colourArguments_defines : ℒₛₑₜ-function₁[V] (colourArguments : V → V) via colourArgumentsDef :=
  .mk fun v => by
    simp [colourArgumentsDef, kpair.π₁.defined.iff, kpair.π₂.defined.iff,
      colourArguments, Pool.slot, tokenVertex]

theorem pathTail_defines : ℒₛₑₜ-function₁[V] (pathTail : V → V) via pathTailDef :=
  .mk fun v => by
    simp [pathTailDef, sdiff.defined.iff, singleton.defined.iff, sInter.defined.iff,
      pathTail, pathMinimum]

noncomputable def coordinateChildren (pool books level token : V) : V := by
  classical
  exact if Coloured pool books level token then
    range (coordinateTuple pool (colourSource token) (pathTail (tokenPath token)) (colourArguments token))
  else ∅

theorem coordinateChildren_defines :
    ℒₛₑₜ-function₄[V] (coordinateChildren : V → V → V → V → V) via coordinateChildrenDef :=
  .mk fun v => by
    classical
    by_cases coloured : Coloured (v 1) (v 2) (v 3) (v 4)
    · simp [coordinateChildrenDef, coloured_defines.iff, range.defined.iff,
        coordinateTuple_defines.iff, colourSource_defines.iff, colourArguments_defines.iff,
        pathTail_defines.iff, kpair.π₂.defined.iff, Pool.zeroDef_defines.iff,
        coordinateChildren, tokenPath, coloured]
    · simp [coordinateChildrenDef, coloured_defines.iff, range.defined.iff,
        coordinateTuple_defines.iff, colourSource_defines.iff, colourArguments_defines.iff,
        pathTail_defines.iff, kpair.π₂.defined.iff, Pool.zeroDef_defines.iff,
        coordinateChildren, tokenPath, coloured, zero_def]

theorem coordinateChildren_defined : ℒₛₑₜ-function₄[V] (coordinateChildren : V → V → V → V → V) :=
  coordinateChildren_defines.to_definable

theorem coordinateChildren_of_coloured {pool books level token : V}
    (coloured : Coloured pool books level token) :
    coordinateChildren pool books level token =
      range (coordinateTuple pool (colourSource token) (pathTail (tokenPath token)) (colourArguments token)) := by
  simp only [coordinateChildren, coloured, ite_true]

theorem coordinateChildren_of_uncoloured {pool books level token : V}
    (uncoloured : ¬ Coloured pool books level token) : coordinateChildren pool books level token = ∅ := by
  simp only [coordinateChildren, uncoloured, ite_false]

theorem coordinateChildren_spec {order : DefinableGlobalWellOrder V} {pool books level token : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) :
    InternallyFinite (coordinateChildren pool books level token) ∧
      coordinateChildren pool books level token ⊆ tokens pool level ∧
      ∀ child ∈ coordinateChildren pool books level token,
        order.relation (tokenVertex child) (tokenVertex token) := by
  classical
  by_cases coloured : Coloured pool books level token
  · obtain ⟨data, nonempty, _, below, descriptor⟩ := coloured.parameters
    rw [coordinateChildren_of_coloured coloured]
    have coordinates := (coordinateTuple_spec closed index descriptor.tuple coloured.1.path nonempty below).1
    refine ⟨coordinates.range_finite, coordinates.entries, ?_⟩
    intro child member
    exact coordinate_vertices_before closed index descriptor.tuple coloured.1.path nonempty below
      coloured.2.1 data.2.2.2 member
  · rw [coordinateChildren_of_uncoloured coloured]
    exact ⟨InternallyFinite.empty, fun _ hit => (not_mem_empty hit).elim,
      fun _ hit => (not_mem_empty hit).elim⟩

noncomputable def tokenParentSystem {order : DefinableGlobalWellOrder V} {pool level : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (books : V) : FiniteParentSystem order where
  carrier := tokens pool level
  vertex := tokenVertex
  vertex_defined := by unfold tokenVertex; definability
  children := coordinateChildren pool books level
  children_defined := by
    let _ := coordinateChildren_defined (V := V)
    exact Language.DefinableFunction₄.comp (F := coordinateChildren)
      (Language.DefinableFunction.const pool) (Language.DefinableFunction.const books)
      (Language.DefinableFunction.const level) (Language.DefinableFunction.projection 0)
  children_inside := fun _ _ => (coordinateChildren_spec closed index).2.1
  children_finite := fun _ _ => (coordinateChildren_spec closed index).1
  children_earlier := fun _ _ => (coordinateChildren_spec closed index).2.2

theorem finite_token_closure {order : DefinableGlobalWellOrder V} {pool level seed : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (books : V)
    (finite : InternallyFinite seed) (typed : seed ⊆ tokens pool level) :
    let system := tokenParentSystem closed index books
    system.Container seed (system.closure seed) ∧
      ∀ Q, system.Closed Q → seed ⊆ Q → system.closure seed ⊆ Q :=
  (tokenParentSystem closed index books).closure_spec finite typed

end OpenTuring.SetTheory.Supported
