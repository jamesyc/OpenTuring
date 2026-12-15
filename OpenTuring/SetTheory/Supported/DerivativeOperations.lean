module
public import OpenTuring.SetTheory.Supported.Derivatives
public import OpenTuring.SetTheory.Actions.Support

/-! Group laws and support transport for actual derivative graphs. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem derivative_identity {order : DefinableGlobalWellOrder V} {pool old level : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (ordinal : IsOrdinal level)
    (above : old ∈ level) :
    derivative pool old level (SetTheory.identity (tokens pool level)) =
      SetTheory.identity (tokens pool old) := by
  have auto := Automorphism.identity closed index (0 : V)
  apply function_ext (auto.derivative_function closed index ordinal above) (identity_mem_function _)
  intro source member target _ entry
  obtain ⟨sourceTyped,targetTyped,raised⟩ := (derivative_entry ..).mp entry
  exact kpair_mem_identity_iff.mpr ⟨member,
    raiseToken_injective sourceTyped targetTyped above (kpair_mem_identity_iff.mp raised).2⟩

theorem derivative_compose {order : DefinableGlobalWellOrder V} {pool books old level first second : V}
    (one : Automorphism pool books level first) (two : Automorphism pool books level second)
    (closed : ClosedPool order pool) (index : level ∈ pool) (ordinal : IsOrdinal level)
    (above : old ∈ level) :
    derivative pool old level (SetTheory.compose first second) =
      SetTheory.compose (derivative pool old level first) (derivative pool old level second) := by
  let _ := one.function
  have firstPerm := one.derivative_permutation closed index ordinal above
  have secondPerm := two.derivative_permutation closed index ordinal above
  apply function_ext ((one.compose two).derivative_function closed index ordinal above)
    (firstPerm.compose secondPerm).function
  intro source sourceIn target _ entry
  obtain ⟨sourceTyped,targetTyped,raised⟩ := (derivative_entry ..).mp entry
  obtain ⟨middle,firstRaised,secondRaised⟩ := kpair_mem_compose_iff.mp raised
  obtain ⟨lower,_,firstLow⟩ := exists_of_mem_function firstPerm.function source sourceIn
  obtain ⟨_,lowerTyped,firstUp⟩ := (derivative_entry ..).mp firstLow
  have middleEq : raiseToken lower level = middle := IsFunction.unique firstUp firstRaised
  have secondLow := (derivative_entry pool old level second lower target).mpr
    ⟨lowerTyped,targetTyped,middleEq.symm ▸ secondRaised⟩
  exact kpair_mem_compose_iff.mpr ⟨lower,firstLow,secondLow⟩

def raisingStepDef : SetTheorySemisentence 3 :=
  “out level token. !raiseTokenDef out token level”

def raisingMapDef : SetTheorySemisentence 4 :=
  “out pool old level. ∃ points, !tokensDef points pool old ∧
    !(parameterGraphDef raisingStepDef) out points level”

def raiseSupportDef : SetTheorySemisentence 5 :=
  f“out pool old level points. out = !image.dfn (!raisingMapDef pool old level) points”

theorem raisingStep_defines :
    ℒₛₑₜ-function₂[V] (fun level token : V => raiseToken token level) via raisingStepDef :=
  .mk fun v => by simp [raisingStepDef,raiseToken_defines.iff]

noncomputable def raisingMap (pool old level : V) : V :=
  parameterGraph (fun level token => raiseToken token level) raisingStep_defines.to_definable
    (tokens pool old) level

theorem raisingMap_defines :
    ℒₛₑₜ-function₃[V] (raisingMap : V → V → V → V) via raisingMapDef :=
  .mk fun v => by
    simp [raisingMapDef,tokensDef_defines.iff,(parameterGraph_defines raisingStep_defines).iff,raisingMap]

theorem raisingMap_entry (pool old level source target : V) :
    (⟨source,target⟩ₖ : V) ∈ raisingMap pool old level ↔
      TokenAt pool old source ∧ target = raiseToken source level := by
  simp only [raisingMap,parameterGraph_apply,mem_tokens]

theorem raisingMap_function {order : DefinableGlobalWellOrder V} {pool old level : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (ordinal : IsOrdinal level)
    (above : old ∈ level) : raisingMap pool old level ∈ tokens pool level ^ tokens pool old := by
  apply parameterGraph_function
  intro source member
  exact (mem_tokens pool level _).mpr
    (raiseToken_typed closed ((mem_tokens pool old source).mp member) ordinal above index)

theorem raisingMap_injective {pool old level : V} (above : old ∈ level) :
    Injective (raisingMap pool old level) := by
  intro first second target one two
  obtain ⟨firstTyped,firstEq⟩ := (raisingMap_entry ..).mp one
  obtain ⟨secondTyped,secondEq⟩ := (raisingMap_entry ..).mp two
  exact raiseToken_injective firstTyped secondTyped above (firstEq.symm.trans secondEq)

noncomputable def raiseSupport (pool old level points : V) : V :=
  image (raisingMap pool old level) points

theorem raiseSupport_defines :
    ℒₛₑₜ-function₄[V] (raiseSupport : V → V → V → V → V) via raiseSupportDef :=
  .mk fun v => by simp [raiseSupportDef,image.defined.iff,raisingMap_defines.iff,raiseSupport]

theorem raiseSupport_member (pool old level points target : V) :
    target ∈ raiseSupport pool old level points ↔
      ∃ source ∈ points, TokenAt pool old source ∧ target = raiseToken source level := by
  simp only [raiseSupport,mem_relationImage,raisingMap_entry]

theorem raiseSupport_typed {order : DefinableGlobalWellOrder V} {pool old level points : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (ordinal : IsOrdinal level)
    (above : old ∈ level) : raiseSupport pool old level points ⊆ tokens pool level := by
  intro target member
  obtain ⟨source,_,typed,rfl⟩ := (raiseSupport_member ..).mp member
  exact (mem_tokens pool level _).mpr (raiseToken_typed closed typed ordinal above index)

theorem raiseSupport_finite {order : DefinableGlobalWellOrder V} {pool old level points : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (ordinal : IsOrdinal level)
    (above : old ∈ level) (finite : InternallyFinite points) (typed : points ⊆ tokens pool old) :
    InternallyFinite (raiseSupport pool old level points) :=
  finite.function_range (restrict_function (raisingMap_function closed index ordinal above) typed)

theorem fixes_derivative_iff {pool old level graph points : V} (typed : points ⊆ tokens pool old) :
    Fixes (derivative pool old level graph) points ↔ Fixes graph (raiseSupport pool old level points) := by
  constructor
  · intro fixed target member
    obtain ⟨source,sourceIn,_,rfl⟩ := (raiseSupport_member ..).mp member
    exact ((derivative_entry ..).mp (fixed source sourceIn)).2.2
  · intro fixed source member
    have sourceTyped := (mem_tokens pool old source).mp (typed source member)
    apply (derivative_readback sourceTyped sourceTyped).mpr
    exact fixed _ ((raiseSupport_member ..).mpr ⟨source,member,sourceTyped,rfl⟩)

theorem supports_raise {order : DefinableGlobalWellOrder V} {pool books old level points : V}
    {H : V → Prop} (closed : ClosedPool order pool) (index : level ∈ pool)
    (ordinal : IsOrdinal level) (above : old ∈ level) (typed : points ⊆ tokens pool old)
    (support : Supports (automorphisms pool books old) H points) :
    Supports (automorphisms pool books level) (fun graph => H (derivative pool old level graph))
      (raiseSupport pool old level points) := by
  intro graph member fixed
  have auto := (mem_automorphisms ..).mp member
  exact support _ ((mem_automorphisms ..).mpr (auto.derivative closed index ordinal above))
    ((fixes_derivative_iff typed).mpr fixed)

end OpenTuring.SetTheory.Supported
