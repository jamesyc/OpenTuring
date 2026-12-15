module
public import OpenTuring.SetTheory.Supported.TypedStageActions
public import OpenTuring.SetTheory.Supported.DerivativeChains
public import OpenTuring.SetTheory.Order.FiniteFamilyUnion

/-! The actual support of each stage object, its lift along a represented
derivative chain, and the finite union of the lifted parameter supports. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem OrdinaryStage.support_exists {pool types books decoders actions height object : V}
    (stage : OrdinaryStage pool types books decoders actions height) (member : object ∈ value types height) :
    ∃ support, InternallyFinite support ∧ support ⊆ tokens pool height ∧
      Supports (automorphisms pool books height)
        (fun graph => (⟨object,object⟩ₖ : V) ∈ value (value actions height) graph) support := by
  obtain ⟨support,finite,typed,supported⟩ := (stage.supported object member).2
  refine ⟨support,finite,typed,?_⟩
  intro graph graphIn fixed
  have entry := stage.action_entries graph graphIn object member
  have same := supported graph graphIn fixed
  change movePreobject (value (lowerFamilies pool books actions height) graph) object = object at same
  simpa only [preobjectAct,same] using entry

theorem OrdinaryStage.lifted_support_exists {order : DefinableGlobalWellOrder V}
    {pool types books decoders actions levels count object : V}
    (stage : OrdinaryStage pool types books decoders actions (znth levels count))
    (chain : LevelChain pool levels count) (closed : ClosedPool order pool)
    (member : object ∈ value types (znth levels count)) :
    ∃ support, InternallyFinite support ∧ support ⊆ tokens pool (znth levels 0) ∧
      Supports (automorphisms pool books (znth levels 0))
        (fun graph => (⟨object,object⟩ₖ : V) ∈
          value (value actions (znth levels count)) (derivativeChain pool levels graph count)) support := by
  obtain ⟨support,finite,typed,supported⟩ := stage.support_exists member
  exact ⟨liftChainSupport pool levels count support,chain.lift_finite closed finite typed,
    chain.lift_typed closed,chain.supports_lift closed typed supported⟩

/-- External finiteness is used only for the fixed list of free parameters.
The supports themselves are arbitrary internally finite sets. -/
theorem parameter_support_union {n : Nat} {pool books top : V}
    (parameters : Fin n → V) (maps : V → Fin n → V)
    (individual : ∀ i, ∃ support, InternallyFinite support ∧ support ⊆ tokens pool top ∧
      Supports (automorphisms pool books top)
        (fun graph => (⟨parameters i,parameters i⟩ₖ : V) ∈ maps graph i) support) :
    ∃ support, InternallyFinite support ∧ support ⊆ tokens pool top ∧
      ∀ graph ∈ automorphisms pool books top, Fixes graph support →
        ∀ i, (⟨parameters i,parameters i⟩ₖ : V) ∈ maps graph i := by
  classical
  choose supports finite typed supported using individual
  refine ⟨finiteFamilyUnion supports,finiteFamilyUnion_finite supports finite,
    finiteFamilyUnion_subset typed,?_⟩
  intro graph graphIn fixed i
  exact supported i graph graphIn (fixed.mono (subset_finiteFamilyUnion supports i))

end OpenTuring.SetTheory.Supported
