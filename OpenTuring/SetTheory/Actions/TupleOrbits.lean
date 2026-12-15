module
public import OpenTuring.SetTheory.Actions.GroupActions
public import OpenTuring.SetTheory.Graphs.TupleImages

/-! Tuple orbits of an internally represented permutation group. A tuple
support makes its transported object independent of the chosen permutation. -/
@[expose] public section

namespace OpenTuring.SetTheory.Actions

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

def tupleOrbitDef : SetTheorySemisentence 3 :=
  “family anchor tuple. ∃ graph ∈ family, !mapsTupleDef graph anchor tuple”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def TupleOrbit (family anchor tuple : V) : Prop := ∃ graph ∈ family, MapsTuple graph anchor tuple

theorem tupleOrbit_defines : ℒₛₑₜ-relation₃[V] (TupleOrbit : V → V → V → Prop) via tupleOrbitDef :=
  .mk fun v => by simp [tupleOrbitDef, mapsTuple_defines.iff, TupleOrbit]

theorem MapsTuple.fixes_range {graph tuple : V} (maps : MapsTuple graph tuple tuple) : Fixes graph (range tuple) := by
  intro point member
  obtain ⟨i, edge⟩ := mem_range_iff.mp member
  have read := maps.2.2.2 i (maps.1.lt_lh_of_mem edge)
  rwa [maps.1.znth_eq_of_mem edge] at read

theorem tupleOrbit_map_iff {carrier family anchor source target moving : V}
    (group : PermutationFamily carrier family) (movingIn : moving ∈ family)
    (maps : MapsTuple moving source target) : TupleOrbit family anchor source ↔ TupleOrbit family anchor target := by
  constructor
  · rintro ⟨graph, graphIn, before⟩
    exact ⟨SetTheory.compose graph moving, group.compose_mem graph graphIn moving movingIn, before.compose maps⟩
  · rintro ⟨graph, graphIn, after⟩
    exact ⟨SetTheory.compose graph (reverseGraph moving),
      group.compose_mem graph graphIn _ (group.reverse_mem moving movingIn), after.compose maps.reverse⟩

theorem GroupAction.tuple_image_unique {carrier family object anchor tuple first second : V}
    {domain : V → Prop} {act : V → V → V}
    (action : GroupAction carrier family domain act) (group : PermutationFamily carrier family)
    (typed : domain object) (support : Supports family (fun graph => act graph object = object) (range anchor))
    (firstIn : first ∈ family) (secondIn : second ∈ family)
    (one : MapsTuple first anchor tuple) (two : MapsTuple second anchor tuple) :
    act first object = act second object := by
  have reverseIn := group.reverse_mem second secondIn
  have loopIn := group.compose_mem first firstIn (reverseGraph second) reverseIn
  have fixed : act (SetTheory.compose first (reverseGraph second)) object = object :=
    support _ loopIn (MapsTuple.fixes_range (one.compose two.reverse))
  rw [action.compose first firstIn (reverseGraph second) reverseIn object typed] at fixed
  have result := congrArg (act second) fixed
  simpa only [action.apply_reverse group secondIn (action.preserves first firstIn object typed)] using result

theorem GroupAction.tuple_support {carrier family object anchor tuple graph : V}
    {domain : V → Prop} {act : V → V → V}
    (action : GroupAction carrier family domain act) (group : PermutationFamily carrier family)
    (typed : domain object) (support : Supports family (fun graph => act graph object = object) (range anchor))
    (anchorTyped : range anchor ⊆ carrier) (graphIn : graph ∈ family) (maps : MapsTuple graph anchor tuple) :
    Supports family (fun moving => act moving (act graph object) = act graph object) (range tuple) := by
  have supported := action.transport_support group typed support anchorTyped graphIn
  rw [maps.image_eq (IsFunction.of_mem (group.permutation graph graphIn).function)] at supported
  exact supported

end OpenTuring.SetTheory.Actions
