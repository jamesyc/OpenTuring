module
public import OpenTuring.SetTheory.Supported.ReadyExtension
public import OpenTuring.SetTheory.Supported.ExternalVertices

/-! The ready-point construction can avoid a represented outside set
and all its incidence requirements beyond the current range. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def FreeFrom (outside old target : V) : Prop :=
  target ∉ outside ∧ ∀ other ∈ outside, other ∉ old →
    ¬TokenIncidence target other ∧ ¬TokenIncidence other target

theorem freeFrom_defined : ℒₛₑₜ-relation₃[V] (FreeFrom : V → V → V → Prop) := by
  let _ := tokenIncidence_defined (V := V)
  unfold FreeFrom
  definability

theorem fresh_match_exists {order : DefinableGlobalWellOrder V}
    {pool books level graph source outside : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (graphIn : graph ∈ pool)
    (iso : PartialIso pool books level graph) (sourceType : TokenAt pool level source)
    (covered : coordinateChildren pool books level source ⊆ domain graph)
    (outsideIn : outside ∈ pool) (outsideType : ∀ token ∈ outside, TokenAt pool level token) :
    ∃ target ∈ pool, PointMatch pool books level graph source target ∧ target ∉ range graph ∧
      FreeFrom outside (range graph) target := by
  have excludedIn := vertexSet_in_pool closed outsideIn outsideType
  have avoidsOutside {target : V} (avoids : tokenVertex target ∉ vertexSet outside) : target ∉ outside := by
    intro member
    exact avoids ((mem_vertexSet outside _).mpr ⟨target, member, rfl⟩)
  rcases sourceType.sort with atom | label
  · let forbidden := externalVertices graph outside (tokenPath source) Pool.IsLabel Pool.isLabel_defined
    have forbiddenIn : forbidden ∈ pool := externalVertices_in_pool closed outsideIn outsideType _ _
    have forbiddenLabels : ∀ vertex ∈ forbidden, Pool.IsLabel vertex :=
      fun _ member => externalVertices_property _ _ member
    have compatible : ∀ old image, (⟨old, image⟩ₖ : V) ∈ graph →
        TokenIncidence source old → tokenVertex image ∉ forbidden := by
      intro old image entry edge
      exact externalVertices_avoids_range outsideType (iso.target_type entry)
        (mem_range_of_kpair_mem entry) ((iso.paths entry).symm.trans edge.1.symm) _ _
    obtain ⟨target, targetIn, matched, fresh, avoids, noEdges⟩ :=
      atom_match_exists_avoiding closed index graphIn iso sourceType atom excludedIn
        forbiddenIn forbiddenLabels compatible
    refine ⟨target, targetIn, matched, fresh, avoidsOutside avoids, ?_⟩
    intro other otherIn otherNew
    constructor
    · intro edge
      have member : tokenVertex other ∈ forbidden := (mem_externalVertices graph outside (tokenPath source)
        Pool.IsLabel Pool.isLabel_defined _).mpr
        ⟨other, otherIn, otherNew, edge.1.symm.trans matched.paths.symm, edge.2.2.1, rfl⟩
      exact noEdges _ member edge.2.2.2
    · intro edge
      exact Pool.atom_not_label ((matched.atoms).mp atom) edge.2.2.1
  · let forbidden := externalVertices graph outside (tokenPath source) Pool.IsAtom Pool.isAtom_defined
    have forbiddenIn : forbidden ∈ pool := externalVertices_in_pool closed outsideIn outsideType _ _
    have forbiddenAtoms : ∀ vertex ∈ forbidden, Pool.IsAtom vertex :=
      fun _ member => externalVertices_property _ _ member
    have compatible : ∀ old image, (⟨old, image⟩ₖ : V) ∈ graph →
        TokenIncidence old source → tokenVertex image ∉ forbidden := by
      intro old image entry edge
      exact externalVertices_avoids_range outsideType (iso.target_type entry)
        (mem_range_of_kpair_mem entry) ((iso.paths entry).symm.trans edge.1) _ _
    have existsMatch : ∃ target ∈ pool, PointMatch pool books level graph source target ∧
        target ∉ range graph ∧ tokenVertex target ∉ vertexSet outside ∧
        ∀ vertex ∈ forbidden, ¬ Pool.Incidence vertex (tokenVertex target) := by
      by_cases coloured : Coloured pool books level source
      · exact coloured_match_exists_avoiding closed index graphIn iso coloured covered excludedIn
          forbiddenIn forbiddenAtoms compatible
      · exact uncoloured_match_exists_avoiding closed index graphIn iso sourceType label coloured excludedIn
          forbiddenIn forbiddenAtoms compatible
    obtain ⟨target, targetIn, matched, fresh, avoids, noEdges⟩ := existsMatch
    refine ⟨target, targetIn, matched, fresh, avoidsOutside avoids, ?_⟩
    intro other otherIn otherNew
    constructor
    · intro edge
      exact Pool.atom_not_label (matched.atoms.mpr edge.2.1) label
    · intro edge
      have member : tokenVertex other ∈ forbidden := (mem_externalVertices graph outside (tokenPath source)
        Pool.IsAtom Pool.isAtom_defined _).mpr
        ⟨other, otherIn, otherNew, edge.1.trans matched.paths.symm, edge.2.1, rfl⟩
      exact noEdges _ member edge.2.2.2

end OpenTuring.SetTheory.Supported
