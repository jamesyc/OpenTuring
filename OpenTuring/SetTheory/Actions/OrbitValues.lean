module
public import OpenTuring.SetTheory.Actions.TupleOrbits

/-! Total orbit decoding with a fixed default off the anchor orbit.
These are relational graph laws; no external choice of a permutation is
used to define a decoder. -/
@[expose] public section

namespace OpenTuring.SetTheory.Actions

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def OrbitValue (family : V) (act : V → V → V) (default original anchor tuple output : V) : Prop :=
  (∃ graph ∈ family, MapsTuple graph anchor tuple ∧ output = act graph original) ∨
    (¬TupleOrbit family anchor tuple ∧ output = default)

theorem orbitValue_defined (family : V) {act : V → V → V} (defined : ℒₛₑₜ-function₂[V] act) (default : V) :
    ℒₛₑₜ-relation₄[V] (OrbitValue family act default) := by
  let _ := defined
  let _ := mapsTuple_defined (V := V)
  let _ := tupleOrbit_defines (V := V) |>.to_definable
  unfold OrbitValue
  definability

theorem GroupAction.orbitValue_exists {carrier family objects default original anchor tuple : V}
    {act : V → V → V} (action : GroupAction carrier family (fun object => object ∈ objects) act)
    (typed : original ∈ objects) (defaultIn : default ∈ objects) :
    ∃ output ∈ objects, OrbitValue family act default original anchor tuple output := by
  classical
  by_cases orbit : TupleOrbit family anchor tuple
  · obtain ⟨graph, graphIn, maps⟩ := orbit
    exact ⟨act graph original, action.preserves graph graphIn original typed,
      Or.inl ⟨graph, graphIn, maps, rfl⟩⟩
  · exact ⟨default, defaultIn, Or.inr ⟨orbit, rfl⟩⟩

theorem GroupAction.orbitValue_unique {carrier family default original anchor tuple first second : V}
    {domain : V → Prop} {act : V → V → V}
    (action : GroupAction carrier family domain act) (group : PermutationFamily carrier family)
    (typed : domain original) (support : Supports family (fun graph => act graph original = original) (range anchor))
    (one : OrbitValue family act default original anchor tuple first)
    (two : OrbitValue family act default original anchor tuple second) : first = second := by
  rcases one with ⟨graph, graphIn, maps, rfl⟩ | ⟨outside, rfl⟩
  · rcases two with ⟨other, otherIn, otherMaps, rfl⟩ | ⟨outside, _⟩
    · exact action.tuple_image_unique group typed support graphIn otherIn maps otherMaps
    · exact (outside ⟨graph, graphIn, maps⟩).elim
  · rcases two with ⟨graph, graphIn, maps, _⟩ | ⟨_, rfl⟩
    · exact (outside ⟨graph, graphIn, maps⟩).elim
    · rfl

theorem GroupAction.orbitValue_anchor {carrier family default original anchor : V}
    {domain : V → Prop} {act : V → V → V}
    (action : GroupAction carrier family domain act) (group : PermutationFamily carrier family)
    (typed : domain original) (sequence : Seq anchor) (anchorTyped : range anchor ⊆ carrier) :
    OrbitValue family act default original anchor anchor original :=
  Or.inl ⟨SetTheory.identity carrier, group.identity_mem, MapsTuple.identity sequence anchorTyped,
    (action.identity original typed).symm⟩

theorem GroupAction.orbitValue_map {carrier family default original anchor source target output graph : V}
    {domain : V → Prop} {act : V → V → V}
    (action : GroupAction carrier family domain act) (group : PermutationFamily carrier family)
    (typed : domain original) (fixedDefault : ∀ moving ∈ family, act moving default = default)
    (read : OrbitValue family act default original anchor source output)
    (graphIn : graph ∈ family) (maps : MapsTuple graph source target) :
    OrbitValue family act default original anchor target (act graph output) := by
  rcases read with ⟨before, beforeIn, beforeMaps, rfl⟩ | ⟨outside, rfl⟩
  · exact Or.inl ⟨SetTheory.compose before graph, group.compose_mem before beforeIn graph graphIn,
      beforeMaps.compose maps, (action.compose before beforeIn graph graphIn original typed).symm⟩
  · exact Or.inr ⟨fun orbit => outside ((tupleOrbit_map_iff group graphIn maps).mpr orbit),
      fixedDefault graph graphIn⟩

theorem GroupAction.orbitValue_support {carrier family default original anchor tuple output : V}
    {domain : V → Prop} {act : V → V → V}
    (action : GroupAction carrier family domain act) (group : PermutationFamily carrier family)
    (typed : domain original) (fixedDefault : ∀ moving ∈ family, act moving default = default)
    (support : Supports family (fun graph => act graph original = original) (range anchor))
    (anchorTyped : range anchor ⊆ carrier) (read : OrbitValue family act default original anchor tuple output) :
    Supports family (fun graph => act graph output = output) (range tuple) := by
  rcases read with ⟨graph, graphIn, maps, rfl⟩ | ⟨_, rfl⟩
  · exact action.tuple_support group typed support anchorTyped graphIn maps
  · exact fun graph graphIn _ => fixedDefault graph graphIn

end OpenTuring.SetTheory.Actions
