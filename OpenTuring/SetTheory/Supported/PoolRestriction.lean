module
public import OpenTuring.SetTheory.Supported.TokenClosures
public import OpenTuring.SetTheory.Order.ClosedPoolOrder

/-! Finite token closure stays in any smaller closed pool containing
the level and the seed.  This is derived from the actual vertex descent. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem TokenAt.mono {first second level token : V} (included : first ⊆ second)
    (formed : TokenAt first level token) : TokenAt second level token :=
  ⟨formed.1, included _ formed.vertex_in, included _ formed.path_in, formed.2.2.2⟩

theorem TokenAt.restrict {order : DefinableGlobalWellOrder V} {big small level token : V}
    (smallClosed : ClosedPool order small) (index : level ∈ small) (formed : TokenAt big level token)
    (vertex : tokenVertex token ∈ small) : TokenAt small level token := by
  rw [formed.1]
  exact TokenAt.code smallClosed index vertex formed.path formed.sort formed.2.2.2.2.2

theorem tokens_mono {first second level : V} (included : first ⊆ second) :
    tokens first level ⊆ tokens second level :=
  fun token member => (mem_tokens second level token).mpr
    (((mem_tokens first level token).mp member).mono included)

theorem coordinateChildren_restrict {order : DefinableGlobalWellOrder V}
    {big small books level parent child : V} (bigClosed : ClosedPool order big) (bigIndex : level ∈ big)
    (smallClosed : ClosedPool order small) (smallIndex : level ∈ small)
    (parentSmall : TokenAt small level parent) (member : child ∈ coordinateChildren big books level parent) :
    TokenAt small level child := by
  have spec := coordinateChildren_spec (books := books) (token := parent) bigClosed bigIndex
  have typed := (mem_tokens big level child).mp (spec.2.1 child member)
  exact typed.restrict smallClosed smallIndex (smallClosed.initial parentSmall.vertex_in (spec.2.2 child member))

theorem tokenClosure_restrict {order : DefinableGlobalWellOrder V} {big small level seed Q : V}
    (bigClosed : ClosedPool order big) (bigIndex : level ∈ big)
    (smallClosed : ClosedPool order small) (smallIndex : level ∈ small) (included : small ⊆ big) (books : V)
    (finite : InternallyFinite seed) (typed : seed ⊆ tokens small level)
    (closure : TokenClosure big books level seed Q) : Q ⊆ tokens small level := by
  have initial : ∀ token ∈ seed, TokenAt small level token :=
    fun token member => (mem_tokens small level token).mp (typed token member)
  have defined : ℒₛₑₜ-predicate[V] (TokenAt small level) := by
    let _ := tokenAt_defined (V := V)
    definability
  have preserved := tokenClosure_preserves bigClosed bigIndex books finite
    (subset_trans typed (tokens_mono included)) closure (TokenAt small level) defined initial
    (fun _ _ smallType _ member => coordinateChildren_restrict bigClosed bigIndex smallClosed smallIndex smallType member)
  exact fun token member => (mem_tokens small level token).mpr (preserved token member)

end OpenTuring.SetTheory.Supported
