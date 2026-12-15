module
public import OpenTuring.SetTheory.Supported.FreshExtension
public import OpenTuring.SetTheory.Supported.Automorphisms
public import OpenTuring.SetTheory.Actions.FixedPoints

/-! Actual finite fresh copies over a closed base, extended to represented
automorphisms of the full pool.  The finite diagram and all its forbidden
incidence sets are constructed in the closed pool. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem identity_freshState {order : DefinableGlobalWellOrder V} {pool books level base outside : V}
    (closed : ClosedPool order pool) (index : level ∈ pool)
    (baseClosed : ClosedTokens pool books level base) (baseFinite : InternallyFinite base) :
    FreshState pool books level base outside (SetTheory.identity base) := by
  have iso := PartialIso.identity closed index baseClosed
  have finite := baseFinite.functionGraph (identity_mem_function base)
  exact ⟨closed.finite finite (iso.graph_subset_pool closed), iso, finite, FreshOver.identity base outside⟩

theorem fresh_partial_copy_exists {order : DefinableGlobalWellOrder V}
    {pool books level base outside requirements : V}
    (closed : ClosedPool order pool) (index : level ∈ pool)
    (baseClosed : ClosedTokens pool books level base) (baseFinite : InternallyFinite base)
    (finite : InternallyFinite requirements) (typed : ∀ token ∈ requirements, TokenAt pool level token)
    (outsideIn : outside ∈ pool) (outsideType : ∀ token ∈ outside, TokenAt pool level token) :
    ∃ graph, FreshState pool books level base outside graph ∧ requirements ⊆ domain graph := by
  obtain ⟨graph, state, _, covers⟩ := fresh_finite_extension closed index
    (identity_freshState closed index baseClosed baseFinite) finite typed outsideIn outsideType
  exact ⟨graph, state, covers⟩

theorem fresh_copy_exists {order : DefinableGlobalWellOrder V}
    {pool books level base outside requirements : V}
    (closed : ClosedPool order pool) (index : level ∈ pool)
    (baseClosed : ClosedTokens pool books level base) (baseFinite : InternallyFinite base)
    (finite : InternallyFinite requirements) (typed : ∀ token ∈ requirements, TokenAt pool level token)
    (outsideIn : outside ∈ pool) (outsideType : ∀ token ∈ outside, TokenAt pool level token) :
    ∃ graph ∈ automorphisms pool books level, Fixes graph base ∧
      ∀ source ∈ requirements, source ∉ base → ∀ target, (⟨source, target⟩ₖ : V) ∈ graph →
        FreeFrom outside base target := by
  obtain ⟨diagram, state, covers⟩ := fresh_partial_copy_exists closed index baseClosed baseFinite
    finite typed outsideIn outsideType
  obtain ⟨graph, member, extension, _⟩ := automorphism_extension_exists closed index state.1 state.2.1
  let auto := (mem_automorphisms pool books level graph).mp member
  let _ := auto.function
  refine ⟨graph, member, fun point pointIn => extension _ (state.2.2.2.1 point pointIn), ?_⟩
  intro source sourceIn notBase target edge
  obtain ⟨image, hit⟩ := mem_domain_iff.mp (covers source sourceIn)
  have same : image = target := IsFunction.unique (extension _ hit) edge
  exact same ▸ state.2.2.2.2 source image hit notBase

end OpenTuring.SetTheory.Supported
