module
public import OpenTuring.SetTheory.Supported.Automorphisms
public import OpenTuring.SetTheory.Actions.Permutations
public import OpenTuring.SetTheory.Graphs.TupleImages
public import OpenTuring.SetTheory.Order.FiniteGraphs

/-! Identity, composition, closed images, and restrictions of the actual
represented automorphisms. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem ClosedTokens.full {order : DefinableGlobalWellOrder V} {pool level : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (books : V) :
    ClosedTokens pool books level (tokens pool level) :=
  ⟨fun token member => (mem_tokens pool level token).mp member,
    fun token _member => (coordinateChildren_spec (books := books) (token := token) closed index).2.1⟩

namespace Automorphism

theorem permutation {pool books level graph : V} (auto : Automorphism pool books level graph) :
    Permutation (tokens pool level) graph := ⟨auto.function_on, auto.injective, auto.range_eq⟩

theorem identity {order : DefinableGlobalWellOrder V} {pool level : V}
    (closed : ClosedPool order pool) (index : level ∈ pool) (books : V) :
    Automorphism pool books level (SetTheory.identity (tokens pool level)) :=
  ⟨PartialIso.identity closed index (ClosedTokens.full closed index books),
    (Permutation.identity _).domain_eq, (Permutation.identity _).onto⟩

theorem compose {pool books level first second : V}
    (one : Automorphism pool books level first) (two : Automorphism pool books level second) :
    Automorphism pool books level (SetTheory.compose first second) := by
  have perm := one.permutation.compose two.permutation
  have sourceClosed : ClosedTokens pool books level (domain (SetTheory.compose first second)) :=
    perm.domain_eq.symm ▸ (one.domain_eq ▸ one.sourceClosed)
  have targetClosed : ClosedTokens pool books level (range (SetTheory.compose first second)) :=
    perm.onto.symm ▸ (two.range_eq ▸ two.targetClosed)
  refine ⟨⟨IsFunction.of_mem perm.function, perm.injective, sourceClosed, targetClosed, ?_, ?_⟩,
    perm.domain_eq, perm.onto⟩
  · intro source target entry
    obtain ⟨middle, firstEdge, secondEdge⟩ := kpair_mem_compose_iff.mp entry
    refine ⟨(one.paths firstEdge).trans (two.paths secondEdge),
      (one.atoms firstEdge).trans (two.atoms secondEdge),
      (one.colours firstEdge).trans (two.colours secondEdge), ?_⟩
    intro coloured
    have firstData := (one.data source middle firstEdge).2.2.2 coloured
    have secondData := (two.data middle target secondEdge).2.2.2 ((one.colours firstEdge).mp coloured)
    exact ⟨firstData.1.trans secondData.1, firstData.2.1.trans secondData.2.1,
      firstData.2.2.compose secondData.2.2⟩
  · intro a b x y firstEdge secondEdge
    obtain ⟨a', firstA, secondA⟩ := kpair_mem_compose_iff.mp firstEdge
    obtain ⟨b', firstB, secondB⟩ := kpair_mem_compose_iff.mp secondEdge
    exact (one.incidence a b a' b' firstA firstB).trans (two.incidence a' b' x y secondA secondB)

theorem image_closed {pool books level graph source : V} (auto : Automorphism pool books level graph)
    (sourceClosed : ClosedTokens pool books level source) : ClosedTokens pool books level (image graph source) := by
  refine ⟨?_, ?_⟩
  · intro target member
    obtain ⟨point, _, edge⟩ := mem_relationImage.mp member
    exact auto.target_type edge
  · intro target member child childIn
    obtain ⟨point, pointIn, edge⟩ := mem_relationImage.mp member
    by_cases coloured : Coloured pool books level target
    · have firstColoured := (auto.colours edge).mpr coloured
      rw [coloured.children_eq] at childIn
      obtain ⟨original, originalIn, childEdge⟩ := (auto.coordinates edge firstColoured).target_member childIn
      rw [← firstColoured.children_eq] at originalIn
      exact mem_relationImage.mpr ⟨original, sourceClosed.2 point pointIn original originalIn, childEdge⟩
    · rw [coordinateChildren_of_uncoloured coloured] at childIn
      exact (not_mem_empty childIn).elim

theorem restrict {pool books level graph source : V} (auto : Automorphism pool books level graph)
    (sourceClosed : ClosedTokens pool books level source) :
    PartialIso pool books level (SetTheory.restrict graph source) := by
  have included : source ⊆ tokens pool level :=
    fun token member => (mem_tokens pool level token).mpr (sourceClosed.1 token member)
  have function := restrict_function auto.function_on included
  have domainEq := domain_eq_of_mem_function function
  let _ := auto.function
  refine ⟨IsFunction.of_mem function,
    fun x y z one two => auto.injective x y z (kpair_mem_restrict_iff.mp one).1 (kpair_mem_restrict_iff.mp two).1,
    domainEq.symm ▸ sourceClosed, auto.image_closed sourceClosed, ?_, ?_⟩
  · intro point target entry
    obtain ⟨original, pointIn⟩ := kpair_mem_restrict_iff.mp entry
    have data := auto.data point target original
    refine ⟨data.1, data.2.1, data.2.2.1, ?_⟩
    intro coloured
    have coordinates := data.2.2.2 coloured
    refine ⟨coordinates.1, coordinates.2.1, coordinates.2.2.1,
      coordinates.2.2.2.1, coordinates.2.2.2.2.1, ?_⟩
    intro i member
    have childIn : znth (parentCoordinates pool point) i ∈ coordinateChildren pool books level point := by
      rw [coloured.children_eq]
      exact mem_range_of_kpair_mem (coordinates.2.2.1.znth member)
    exact kpair_mem_restrict_iff.mpr ⟨coordinates.2.2.2.2.2 i member,
      sourceClosed.2 point pointIn _ childIn⟩
  · intro a b x y first second
    exact auto.incidence a b x y (kpair_mem_restrict_iff.mp first).1 (kpair_mem_restrict_iff.mp second).1

theorem image_finite {pool books level graph source : V} (auto : Automorphism pool books level graph)
    (finite : InternallyFinite source) (typed : ∀ token ∈ source, TokenAt pool level token) :
    InternallyFinite (image graph source) :=
  finite.function_range (restrict_function auto.function_on
    (fun token member => (mem_tokens pool level token).mpr (typed token member)))

end Automorphism

end OpenTuring.SetTheory.Supported
