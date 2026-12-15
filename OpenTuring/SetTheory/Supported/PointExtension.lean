module
public import OpenTuring.SetTheory.Supported.PartialIsomorphisms

/-! Inserting a matched fresh pair extends an actual represented
partial isomorphism.  Coordinate matching is required in the old graph. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem tokenIncidence_irrefl (token : V) : ¬ TokenIncidence token token :=
  fun h => Pool.atom_not_label h.2.1 h.2.2.1

theorem atom_uncoloured {pool books level token : V} (atom : Pool.IsAtom (tokenVertex token)) :
    ¬ Coloured pool books level token := fun coloured => Pool.atom_not_label atom coloured.2.1

theorem ClosedTokens.insert {pool books level Q token : V} (closed : ClosedTokens pool books level Q)
    (typed : TokenAt pool level token) (children : coordinateChildren pool books level token ⊆ Q) :
    ClosedTokens pool books level (insert token Q) := by
  constructor
  · intro t member
    rcases mem_insert.mp member with same | old
    · exact same.symm ▸ typed
    · exact closed.1 t old
  · intro t member child childIn
    apply mem_insert.mpr
    apply Or.inr
    rcases mem_insert.mp member with same | old
    · exact children child (same ▸ childIn)
    · exact closed.2 t old child childIn

structure PointMatch (pool books level graph source target : V) : Prop where
  sourceType : TokenAt pool level source
  targetType : TokenAt pool level target
  paths : tokenPath source = tokenPath target
  atoms : Pool.IsAtom (tokenVertex source) ↔ Pool.IsAtom (tokenVertex target)
  colours : Coloured pool books level source ↔ Coloured pool books level target
  coordinates : Coloured pool books level source → colourSource source = colourSource target ∧
    colourCode source = colourCode target ∧
    MapsTuple graph (parentCoordinates pool source) (parentCoordinates pool target)
  incidence_left : ∀ a b, (⟨a, b⟩ₖ : V) ∈ graph → (TokenIncidence source a ↔ TokenIncidence target b)
  incidence_right : ∀ a b, (⟨a, b⟩ₖ : V) ∈ graph → (TokenIncidence a source ↔ TokenIncidence b target)

namespace PointMatch

theorem source_children {pool books level graph source target : V}
    (matched : PointMatch pool books level graph source target) :
    coordinateChildren pool books level source ⊆ domain graph := by
  by_cases coloured : Coloured pool books level source
  · rw [coloured.children_eq]
    exact (matched.coordinates coloured).2.2.source_subset
  · rw [coordinateChildren_of_uncoloured coloured]
    exact fun _ hit => (not_mem_empty hit).elim

theorem target_children {pool books level graph source target : V}
    (matched : PointMatch pool books level graph source target) :
    coordinateChildren pool books level target ⊆ range graph := by
  by_cases coloured : Coloured pool books level target
  · rw [coloured.children_eq]
    exact (matched.coordinates (matched.colours.mpr coloured)).2.2.target_subset
  · rw [coordinateChildren_of_uncoloured coloured]
    exact fun _ hit => (not_mem_empty hit).elim

end PointMatch

theorem PartialIso.insert {pool books level graph source target : V}
    (iso : PartialIso pool books level graph) (matched : PointMatch pool books level graph source target)
    (sourceNew : source ∉ domain graph) (targetNew : target ∉ range graph) :
    PartialIso pool books level (Insert.insert (⟨source, target⟩ₖ : V) graph) := by
  let _ := iso.function
  have includes : graph ⊆ Insert.insert (⟨source, target⟩ₖ : V) graph :=
    fun _ member => mem_insert.mpr (.inr member)
  refine ⟨IsFunction.insert graph source target sourceNew, injective_insert iso.injective targetNew, ?_, ?_, ?_, ?_⟩
  · rw [domain_insert]
    exact iso.sourceClosed.insert matched.sourceType matched.source_children
  · rw [range_insert]
    exact iso.targetClosed.insert matched.targetType matched.target_children
  · intro a b member
    rcases mem_insert.mp member with same | old
    · obtain ⟨rfl, rfl⟩ := kpair_inj same
      refine ⟨matched.paths, matched.atoms, matched.colours, ?_⟩
      intro coloured
      have coordinates := matched.coordinates coloured
      exact ⟨coordinates.1, coordinates.2.1, coordinates.2.2.mono includes⟩
    · have preserved := iso.data a b old
      refine ⟨preserved.1, preserved.2.1, preserved.2.2.1, ?_⟩
      intro coloured
      have coordinates := preserved.2.2.2 coloured
      exact ⟨coordinates.1, coordinates.2.1, coordinates.2.2.mono includes⟩
  · intro a b x y first second
    rcases mem_insert.mp first with firstNew | firstOld
    · obtain ⟨rfl, rfl⟩ := kpair_inj firstNew
      rcases mem_insert.mp second with secondNew | secondOld
      · obtain ⟨rfl, rfl⟩ := kpair_inj secondNew
        exact iff_of_false (tokenIncidence_irrefl _) (tokenIncidence_irrefl _)
      · exact matched.incidence_left b y secondOld
    · rcases mem_insert.mp second with secondNew | secondOld
      · obtain ⟨rfl, rfl⟩ := kpair_inj secondNew
        exact matched.incidence_right a x firstOld
      · exact iso.incidence a b x y firstOld secondOld

end OpenTuring.SetTheory.Supported
