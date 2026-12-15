module
public import OpenTuring.SetTheory.Supported.LabelImages

/-! Reservoir zero gives a label with no colour on any path, and hence
an actual fresh image for an uncoloured label in a partial isomorphism. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem zero_reservoir_uncoloured {pool books level token : V}
    (zero : Pool.reservoir (tokenVertex token) = 0) : ¬ Coloured pool books level token := by
  intro coloured
  obtain ⟨data, _⟩ := coloured.parameters
  have impossible := zero.symm.trans data.2.2.1
  have member : ({colourSource token} : V) ∈ (⟨colourSource token, pathMinimum (tokenPath token)⟩ₖ : V) := by
    simp [kpair]
  rw [← impossible, zero_def] at member
  exact not_mem_empty member

theorem uncoloured_point_match {pool books level graph source excluded target : V}
    (sourceType : TokenAt pool level source) (sourceLabel : Pool.IsLabel (tokenVertex source))
    (uncoloured : ¬ Coloured pool books level source)
    (image : LabelImage pool level graph source 0 0 excluded target) :
    PointMatch pool books level graph source target := by
  have targetUncoloured : ¬ Coloured pool books level target := zero_reservoir_uncoloured image.reservoir_eq
  refine ⟨sourceType, image.type, image.path.symm,
    iff_of_false (fun atom => Pool.atom_not_label atom sourceLabel) (fun atom => Pool.atom_not_label atom image.label),
    iff_of_false uncoloured targetUncoloured, fun coloured => (uncoloured coloured).elim, ?_, image.incidence⟩
  intro old mapped _
  exact iff_of_false (fun edge => Pool.atom_not_label edge.2.1 sourceLabel)
    (fun edge => Pool.atom_not_label edge.2.1 image.label)

theorem uncoloured_match_exists_avoiding {order : DefinableGlobalWellOrder V} {pool books level graph source excluded forbidden : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (graphIn : graph ∈ pool)
    (iso : PartialIso pool books level graph) (sourceType : TokenAt pool level source)
    (sourceLabel : Pool.IsLabel (tokenVertex source)) (uncoloured : ¬ Coloured pool books level source)
    (excludedIn : excluded ∈ pool) (forbiddenIn : forbidden ∈ pool)
    (forbiddenAtoms : ∀ vertex ∈ forbidden, Pool.IsAtom vertex)
    (compatible : ∀ old image, (⟨old, image⟩ₖ : V) ∈ graph →
      TokenIncidence old source → tokenVertex image ∉ forbidden) :
    ∃ target ∈ pool, PointMatch pool books level graph source target ∧ target ∉ range graph ∧
      tokenVertex target ∉ excluded ∧
      ∀ vertex ∈ forbidden, ¬ Pool.Incidence vertex (tokenVertex target) := by
  have zeroIn : (0 : V) ∈ pool := by simpa only [zero_def] using closed.empty
  obtain ⟨target, targetIn, image, noEdges⟩ := label_image_exists_avoiding closed index graphIn iso
    sourceType sourceLabel zeroIn zeroIn excludedIn forbiddenIn forbiddenAtoms compatible
  exact ⟨target, targetIn, uncoloured_point_match sourceType sourceLabel uncoloured image,
    image.fresh, image.avoids, noEdges⟩

theorem uncoloured_match_exists {order : DefinableGlobalWellOrder V} {pool books level graph source excluded : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (graphIn : graph ∈ pool)
    (iso : PartialIso pool books level graph) (sourceType : TokenAt pool level source)
    (sourceLabel : Pool.IsLabel (tokenVertex source)) (uncoloured : ¬ Coloured pool books level source)
    (excludedIn : excluded ∈ pool) :
    ∃ target ∈ pool, PointMatch pool books level graph source target ∧ target ∉ range graph ∧
      tokenVertex target ∉ excluded := by
  obtain ⟨target, targetIn, matched, fresh, avoids, _⟩ := uncoloured_match_exists_avoiding
    closed index graphIn iso sourceType sourceLabel uncoloured excludedIn closed.empty
    (fun _ member => (not_mem_empty member).elim) (fun _ _ _ _ member => not_mem_empty member)
  exact ⟨target, targetIn, matched, fresh, avoids⟩

theorem uncoloured_extension_exists {order : DefinableGlobalWellOrder V}
    {pool books level graph source excluded : V} (closed : ClosedPool order pool) (index : level ∈ pool)
    (graphIn : graph ∈ pool) (iso : PartialIso pool books level graph) (sourceType : TokenAt pool level source)
    (sourceLabel : Pool.IsLabel (tokenVertex source)) (uncoloured : ¬ Coloured pool books level source)
    (sourceNew : source ∉ domain graph) (excludedIn : excluded ∈ pool) :
    ∃ target ∈ pool, PartialIso pool books level (insert (⟨source, target⟩ₖ : V) graph) ∧
      insert (⟨source, target⟩ₖ : V) graph ∈ pool ∧ tokenVertex target ∉ excluded := by
  obtain ⟨target, targetIn, matched, fresh, avoids⟩ :=
    uncoloured_match_exists closed index graphIn iso sourceType sourceLabel uncoloured excludedIn
  exact ⟨target, targetIn, iso.insert matched sourceNew fresh,
    closed.insert graphIn (closed.orderedPair (sourceType.in_closedPool closed) targetIn), avoids⟩

end OpenTuring.SetTheory.Supported
