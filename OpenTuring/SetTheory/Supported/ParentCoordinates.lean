module
public import OpenTuring.SetTheory.Supported.CoordinateChildren

/-! Canonical coordinate tuples and their fixed first-order definitions. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

def colourCodeDef : SetTheorySemisentence 2 :=
  f“out token. out = !kpair.π₁.dfn (!kpair.π₁.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn (!kpair.π₁.dfn token))))”

def parentCoordinatesDef : SetTheorySemisentence 3 :=
  f“out pool token. out = !coordinateTupleDef pool (!colourSourceDef token)
    (!pathTailDef (!kpair.π₂.dfn token)) (!colourArgumentsDef token)”

def tokenIncidenceDef : SetTheorySemisentence 2 :=
  f“first second. !kpair.π₂.dfn first = !kpair.π₂.dfn second ∧
    !Pool.isAtomDef (!kpair.π₁.dfn first) ∧ !Pool.isLabelDef (!kpair.π₁.dfn second) ∧
    !Pool.incidenceDef (!kpair.π₁.dfn first) (!kpair.π₁.dfn second)”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem colourCode_defines : ℒₛₑₜ-function₁[V] (colourCode : V → V) via colourCodeDef :=
  .mk fun v => by
    simp [colourCodeDef, kpair.π₁.defined.iff, kpair.π₂.defined.iff, colourCode, Pool.slot, tokenVertex]

noncomputable def parentCoordinates (pool token : V) : V :=
  coordinateTuple pool (colourSource token) (pathTail (tokenPath token)) (colourArguments token)

theorem parentCoordinates_defines :
    ℒₛₑₜ-function₂[V] (parentCoordinates : V → V → V) via parentCoordinatesDef :=
  .mk fun v => by
    simp [parentCoordinatesDef, coordinateTuple_defines.iff, colourSource_defines.iff,
      pathTail_defines.iff, kpair.π₂.defined.iff, colourArguments_defines.iff, parentCoordinates, tokenPath]

theorem parentCoordinates_defined : ℒₛₑₜ-function₂[V] (parentCoordinates : V → V → V) :=
  parentCoordinates_defines.to_definable

theorem tokenIncidence_defines : ℒₛₑₜ-relation[V] (TokenIncidence : V → V → Prop) via tokenIncidenceDef :=
  .mk fun v => by
    simp [tokenIncidenceDef, kpair.π₁.defined.iff, kpair.π₂.defined.iff,
      Pool.isAtom_defines.iff, Pool.isLabel_defines.iff, Pool.incidence_defines.iff,
      TokenIncidence, tokenVertex, tokenPath]

theorem Coloured.coordinates_typed {order : DefinableGlobalWellOrder V} {pool books level token : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (coloured : Coloured pool books level token) :
    TokenTuple pool level (parentCoordinates pool token) := by
  obtain ⟨_, nonempty, _, below, descriptor⟩ := coloured.parameters
  exact (coordinateTuple_spec closed index descriptor.tuple coloured.1.path nonempty below).1

theorem Coloured.children_eq {pool books level token : V} (coloured : Coloured pool books level token) :
    coordinateChildren pool books level token = range (parentCoordinates pool token) :=
  coordinateChildren_of_coloured coloured

end OpenTuring.SetTheory.Supported
