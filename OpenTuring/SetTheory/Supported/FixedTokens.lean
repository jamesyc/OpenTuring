module
public import OpenTuring.SetTheory.Supported.FreshCopies

/-! Fixed tokens of a finite pointwise stabilizer are exactly the least
coordinate closure.  Moving a token outside that closure is witnessed by
an actual fresh-copy automorphism. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem Automorphism.fixes_closure {order : DefinableGlobalWellOrder V}
    {pool books level graph seed Q : V} (closed : ClosedPool order pool) (index : level ∈ pool)
    (auto : Automorphism pool books level graph) (finite : InternallyFinite seed)
    (typed : seed ⊆ tokens pool level) (closure : TokenClosure pool books level seed Q)
    (fixed : Fixes graph seed) : Fixes graph Q := by
  apply tokenClosure_preserves closed index books finite typed closure
    (fun point => (⟨point, point⟩ₖ : V) ∈ graph) (by definability) fixed
  intro token _ entry child member
  by_cases coloured : Coloured pool books level token
  · rw [coloured.children_eq] at member
    have maps := auto.coordinates entry coloured
    obtain ⟨i, edge⟩ := mem_range_iff.mp member
    have read := maps.2.2.2 i (maps.1.lt_lh_of_mem edge)
    rwa [maps.1.znth_eq_of_mem edge] at read
  · rw [coordinateChildren_of_uncoloured coloured] at member
    exact (not_mem_empty member).elim

theorem fixed_tokens_iff {order : DefinableGlobalWellOrder V}
    {pool books level seed Q token : V} (closed : ClosedPool order pool) (index : level ∈ pool)
    (finite : InternallyFinite seed) (typed : seed ⊆ tokens pool level)
    (closure : TokenClosure pool books level seed Q) (tokenType : TokenAt pool level token) :
    (∀ graph ∈ automorphisms pool books level, Fixes graph seed → (⟨token, token⟩ₖ : V) ∈ graph) ↔ token ∈ Q := by
  constructor
  · intro fixed
    by_contra outside
    obtain ⟨actual, actualFinite, actualClosure, _⟩ := tokenClosure_exists closed index books finite typed
    have qFinite : InternallyFinite Q := (closure.unique actualClosure).symm ▸ actualFinite
    have singletonFinite : InternallyFinite ({token} : V) := by
      simpa using (InternallyFinite.empty (V := V)).insert token
    have singletonType : ∀ point ∈ ({token} : V), TokenAt pool level point :=
      fun point member => (mem_singleton_iff.mp member).symm ▸ tokenType
    obtain ⟨graph, member, fixes, fresh⟩ := fresh_copy_exists closed index closure.1 qFinite
      singletonFinite singletonType (closed.singleton (tokenType.in_closedPool closed)) singletonType
    have edge := fixed graph member (fixes.mono closure.2.1)
    exact (fresh token (mem_singleton_iff.mpr rfl) outside token edge).1 (mem_singleton_iff.mpr rfl)
  · intro member graph graphIn fixed
    exact (((mem_automorphisms pool books level graph).mp graphIn).fixes_closure
      closed index finite typed closure fixed) token member

end OpenTuring.SetTheory.Supported
