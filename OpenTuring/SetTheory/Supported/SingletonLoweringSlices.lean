module
public import OpenTuring.SetTheory.Supported.SingletonLoweringGraphs

/-! The slice of a higher support whose paths have a specified previous
level.  It is an actual finite internal set. Fixedness of this slice gives
the overlap and cross-incidence conditions needed for singleton lowering. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

def lowerSupportSliceDef : SetTheorySemisentence 5 :=
  f“out pool old level points. ∀ token, token ∈ out ↔
    token ∈ !tokensDef pool old ∧ !raiseTokenDef token level ∈ points”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def lowerSupportSlice (pool old level points : V) : V :=
  sep (tokens pool old) (fun token => raiseToken token level ∈ points)
    (by have := (raiseToken_defines (V := V)).to_definable; definability)

theorem lowerSupportSlice_member (pool old level points token : V) :
    token ∈ lowerSupportSlice pool old level points ↔
      TokenAt pool old token ∧ raiseToken token level ∈ points := by
  simp only [lowerSupportSlice,mem_sep_iff,mem_tokens]

theorem lowerSupportSlice_defines :
    ℒₛₑₜ-function₄[V] (lowerSupportSlice : V → V → V → V → V) via lowerSupportSliceDef :=
  .mk fun v => by
    simp [lowerSupportSliceDef,tokensDef_defines.iff,raiseToken_defines.iff,
      mem_ext_iff (y := lowerSupportSlice (v 1) (v 2) (v 3) (v 4)),lowerSupportSlice_member,mem_tokens]

theorem lowerSupportSlice_defined :
    ℒₛₑₜ-function₄[V] (lowerSupportSlice : V → V → V → V → V) :=
  lowerSupportSlice_defines.to_definable

theorem lowerSupportSlice_typed (pool old level points : V) :
    lowerSupportSlice pool old level points ⊆ tokens pool old := by
  intro token member
  exact (mem_tokens ..).mpr ((lowerSupportSlice_member ..).mp member).1

theorem lowerSupportSlice_finite {pool old level points : V}
    (above : old ∈ level) (finite : InternallyFinite points) :
    InternallyFinite (lowerSupportSlice pool old level points) := by
  apply finite.of_injection
  apply cardLE_of_definable (fun token => raiseToken token level)
    (by have := (raiseToken_defines (V := V)).to_definable; definability)
  · intro token member
    exact ((lowerSupportSlice_member ..).mp member).2
  · intro one oneIn two twoIn same
    exact raiseToken_injective ((lowerSupportSlice_member ..).mp oneIn).1
      ((lowerSupportSlice_member ..).mp twoIn).1 above same

theorem lowerToken_typed_of_proper {pool old level source target : V}
    (proper : old ≠ 0) (sourceTyped : TokenAt pool old source)
    (targetTyped : TokenAt pool level target) (above : old ∈ level)
    (paths : tokenPath target = insert level (tokenPath source)) :
    TokenAt pool old (lowerToken target level) := by
  have deleted : tokenPath target \ ({level} : V) = tokenPath source := by
    rw [paths,sourceTyped.path.raise_delete above]
  apply (tokenAt_iff_exists pool old _).mpr
  refine ⟨tokenVertex target,targetTyped.vertex_in,tokenPath source,sourceTyped.path_in,
    ?_,sourceTyped.path,targetTyped.sort,fun raw => (proper raw).elim⟩
  simp only [lowerToken,deleted]

theorem lowerSupportSlice_of_same_path {pool old level points source target : V}
    (proper : old ≠ 0) (sourceTyped : TokenAt pool old source)
    (targetTyped : TokenAt pool level target) (above : old ∈ level)
    (paths : tokenPath target = insert level (tokenPath source)) (member : target ∈ points) :
    lowerToken target level ∈ lowerSupportSlice pool old level points := by
  have levelProper : level ≠ 0 := by
    intro same
    exact not_mem_empty (by simpa only [same,zero_def] using above)
  exact (lowerSupportSlice_member ..).mpr
    ⟨lowerToken_typed_of_proper proper sourceTyped targetTyped above paths,
      (raiseToken_lower targetTyped levelProper).symm ▸ member⟩

theorem Automorphism.raise_fixed_cross {pool books old level graph points source target other : V}
    (auto : Automorphism pool books old graph) (proper : old ≠ 0) (above : old ∈ level)
    (fixed : Fixes graph (lowerSupportSlice pool old level points))
    (edge : (⟨source,target⟩ₖ : V) ∈ graph) (otherTyped : TokenAt pool level other)
    (otherIn : other ∈ points) :
    (TokenIncidence (raiseToken source level) other ↔ TokenIncidence (raiseToken target level) other) ∧
    (TokenIncidence other (raiseToken source level) ↔ TokenIncidence other (raiseToken target level)) := by
  have sourceTyped := auto.source_type edge
  have targetTyped := auto.target_type edge
  have raisedPaths : tokenPath (raiseToken source level) = tokenPath (raiseToken target level) := by
    simp only [raiseToken_path,auto.paths edge]
  by_cases paths : tokenPath other = insert level (tokenPath source)
  · have lowerTyped := lowerToken_typed_of_proper proper sourceTyped otherTyped above paths
    have lowerIn := lowerSupportSlice_of_same_path proper sourceTyped otherTyped above paths otherIn
    have lowerFixed := fixed _ lowerIn
    have levelProper : level ≠ 0 := by
      intro same
      exact not_mem_empty (by simpa only [same,zero_def] using above)
    have recovery := raiseToken_lower otherTyped levelProper
    constructor
    · have same := (raiseToken_incidence sourceTyped lowerTyped above).trans
        ((auto.incidence source (lowerToken other level) target (lowerToken other level) edge lowerFixed).trans
          (raiseToken_incidence targetTyped lowerTyped above).symm)
      simpa only [recovery] using same
    · have same := (raiseToken_incidence lowerTyped sourceTyped above).trans
        ((auto.incidence (lowerToken other level) source (lowerToken other level) target lowerFixed edge).trans
          (raiseToken_incidence lowerTyped targetTyped above).symm)
      simpa only [recovery] using same
  · have different : tokenPath other ≠ tokenPath (raiseToken source level) := by
      simpa only [raiseToken_path] using paths
    constructor
    · constructor
      · exact fun hit => (different hit.1.symm).elim
      · exact fun hit => (different (raisedPaths.trans hit.1).symm).elim
    · constructor
      · exact fun hit => (different hit.1).elim
      · exact fun hit => (different (hit.1.trans raisedPaths.symm)).elim

end OpenTuring.SetTheory.Supported
