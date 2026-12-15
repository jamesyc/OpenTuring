module
public import OpenTuring.SetTheory.Supported.SingletonLoweringSlices
public import OpenTuring.SetTheory.Supported.Amalgamation

/-! A lower automorphism fixing the appropriate slice of a higher support
includes, on any finite marked closed domain, to a higher automorphism fixing
that entire support. This is obtained by the existing actual back-and-forth
extension theorem, after verifying the finite union diagram. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem Automorphism.raise_adjoin_identity {order : DefinableGlobalWellOrder V}
    {pool books old level graph source fixed marker : V} (closed : ClosedPool order pool)
    (oldIndex : old ∈ pool) (index : level ∈ pool) (ordinal : IsOrdinal level)
    (proper : old ≠ 0) (above : old ∈ level) (auto : Automorphism pool books old graph)
    (sourceClosed : ClosedTokens pool books old source)
    (marked : ∀ token ∈ source, Marked marker token)
    (fixedClosed : ClosedTokens pool books level fixed)
    (sliceFixed : Fixes graph (lowerSupportSlice pool old level fixed)) :
    PartialIso pool books level
      (raiseGraph pool old level (SetTheory.restrict graph source) ∪ SetTheory.identity fixed) := by
  let _ := auto.function
  have restrictedFunction := restrict_function auto.function_on
    (fun token member => (mem_tokens ..).mpr (sourceClosed.1 token member))
  have domainEq := domain_eq_of_mem_function restrictedFunction
  have markedDomain : ∀ token ∈ domain (SetTheory.restrict graph source), Marked marker token := by
    simpa only [domainEq] using marked
  have raised := (auto.restrict sourceClosed).raise_marked closed oldIndex index ordinal proper above markedDomain
  apply raised.union (PartialIso.identity closed index fixedClosed)
  · intro x y z first second
    obtain ⟨a,b,aTyped,_bTyped,part,rfl,rfl⟩ := raiseGraph_entry.mp first
    obtain ⟨aIn,rfl⟩ := kpair_mem_identity_iff.mp second
    have fixedA := sliceFixed a ((lowerSupportSlice_member ..).mpr ⟨aTyped,aIn⟩)
    exact congrArg (fun point => raiseToken point level)
      (IsFunction.unique (kpair_mem_restrict_iff.mp part).1 fixedA)
  · intro x y z first second
    obtain ⟨a,b,_aTyped,bTyped,part,rfl,rfl⟩ := raiseGraph_entry.mp first
    obtain ⟨bIn,same⟩ := kpair_mem_identity_iff.mp second
    have fixedB := sliceFixed b ((lowerSupportSlice_member ..).mpr ⟨bTyped,same ▸ bIn⟩)
    have sourceEq := auto.injective _ _ _ (kpair_mem_restrict_iff.mp part).1 fixedB
    exact (congrArg (fun point => raiseToken point level) sourceEq).trans same.symm
  · intro a b x y first second
    obtain ⟨bIn,rfl⟩ := kpair_mem_identity_iff.mp second
    obtain ⟨a',x',_,_,part,rfl,rfl⟩ := raiseGraph_entry.mp first
    exact (auto.raise_fixed_cross proper above sliceFixed (kpair_mem_restrict_iff.mp part).1
      (fixedClosed.1 b bIn) bIn).1
  · intro a b x y first second
    obtain ⟨bIn,rfl⟩ := kpair_mem_identity_iff.mp second
    obtain ⟨a',x',_,_,part,rfl,rfl⟩ := raiseGraph_entry.mp first
    exact (auto.raise_fixed_cross proper above sliceFixed (kpair_mem_restrict_iff.mp part).1
      (fixedClosed.1 b bIn) bIn).2

theorem Automorphism.raise_extension {order : DefinableGlobalWellOrder V}
    {pool books old level graph source fixed marker : V} (closed : ClosedPool order pool)
    (oldIndex : old ∈ pool) (index : level ∈ pool) (ordinal : IsOrdinal level)
    (proper : old ≠ 0) (above : old ∈ level) (auto : Automorphism pool books old graph)
    (sourceClosed : ClosedTokens pool books old source) (sourceFinite : InternallyFinite source)
    (marked : ∀ token ∈ source, Marked marker token)
    (fixedClosed : ClosedTokens pool books level fixed) (fixedFinite : InternallyFinite fixed)
    (sliceFixed : Fixes graph (lowerSupportSlice pool old level fixed)) :
    ∃ lifted ∈ automorphisms pool books level, Fixes lifted fixed ∧
      raiseGraph pool old level (SetTheory.restrict graph source) ⊆ lifted := by
  have initial := auto.raise_adjoin_identity closed oldIndex index ordinal proper above
    sourceClosed marked fixedClosed sliceFixed
  have restrictedFunction := restrict_function auto.function_on
    (fun token member => (mem_tokens ..).mpr (sourceClosed.1 token member))
  have domainEq := domain_eq_of_mem_function restrictedFunction
  have finiteDomain : InternallyFinite (domain
      (raiseGraph pool old level (SetTheory.restrict graph source) ∪ SetTheory.identity fixed)) := by
    rw [domain_union,raiseGraph_domain closed index ordinal above (auto.restrict sourceClosed),
      domainEq,domain_eq_of_mem_function (identity_mem_function fixed)]
    exact (raiseSupport_finite closed index ordinal above sourceFinite
      (fun token member => (mem_tokens ..).mpr (sourceClosed.1 token member))).union fixedFinite
  have finiteGraph := finiteDomain.functionGraph initial.function.mem_function
  have seedIn := closed.finite finiteGraph (initial.graph_subset_pool closed)
  obtain ⟨lifted,liftedIn,includes,_⟩ := automorphism_extension_exists closed index seedIn initial
  refine ⟨lifted,liftedIn,?_,?_⟩
  · exact fun token member => includes _ (mem_union_iff.mpr (.inr
      (kpair_mem_identity_iff.mpr ⟨member,rfl⟩)))
  · exact fun edge member => includes edge (mem_union_iff.mpr (.inl member))

theorem Automorphism.derivative_agrees_of_raise_extension {order : DefinableGlobalWellOrder V}
    {pool books old level graph lifted source : V} (closed : ClosedPool order pool)
    (index : level ∈ pool) (ordinal : IsOrdinal level) (above : old ∈ level)
    (auto : Automorphism pool books old graph) (higher : Automorphism pool books level lifted)
    (typed : source ⊆ tokens pool old)
    (includes : raiseGraph pool old level (SetTheory.restrict graph source) ⊆ lifted) :
    ∀ point ∈ source, ∀ target, (⟨point,target⟩ₖ : V) ∈ Supported.derivative pool old level lifted ↔
      (⟨point,target⟩ₖ : V) ∈ graph := by
  let _ := IsFunction.of_mem (higher.derivative_function closed index ordinal above)
  have sends : ∀ point ∈ source, ∀ target, (⟨point,target⟩ₖ : V) ∈ graph →
      (⟨point,target⟩ₖ : V) ∈ Supported.derivative pool old level lifted := by
    intro point member target edge
    apply (derivative_readback (auto.source_type edge) (auto.target_type edge)).mpr
    apply includes
    exact (raiseGraph_readback (auto.source_type edge) (auto.target_type edge) above).mpr
      (kpair_mem_restrict_iff.mpr ⟨edge,member⟩)
  intro point member target
  constructor
  · intro edge
    obtain ⟨expected,_,expectedEdge⟩ := exists_of_mem_function auto.function_on point (typed point member)
    have same : target = expected := IsFunction.unique edge (sends point member expected expectedEdge)
    exact same.symm ▸ expectedEdge
  · exact sends point member target

theorem Automorphism.raise_extension_agrees {order : DefinableGlobalWellOrder V}
    {pool books old level graph source fixed marker : V} (closed : ClosedPool order pool)
    (oldIndex : old ∈ pool) (index : level ∈ pool) (ordinal : IsOrdinal level)
    (proper : old ≠ 0) (above : old ∈ level) (auto : Automorphism pool books old graph)
    (sourceClosed : ClosedTokens pool books old source) (sourceFinite : InternallyFinite source)
    (marked : ∀ token ∈ source, Marked marker token)
    (fixedClosed : ClosedTokens pool books level fixed) (fixedFinite : InternallyFinite fixed)
    (sliceFixed : Fixes graph (lowerSupportSlice pool old level fixed)) :
    ∃ lifted ∈ automorphisms pool books level, Fixes lifted fixed ∧
      ∀ point ∈ source, ∀ target, (⟨point,target⟩ₖ : V) ∈ Supported.derivative pool old level lifted ↔
        (⟨point,target⟩ₖ : V) ∈ graph := by
  obtain ⟨lifted,liftedIn,fixed,includes⟩ := auto.raise_extension closed oldIndex index ordinal proper above
    sourceClosed sourceFinite marked fixedClosed fixedFinite sliceFixed
  exact ⟨lifted,liftedIn,fixed,auto.derivative_agrees_of_raise_extension closed index ordinal above
    ((mem_automorphisms ..).mp liftedIn)
    (fun token member => (mem_tokens ..).mpr (sourceClosed.1 token member)) includes⟩

end OpenTuring.SetTheory.Supported
