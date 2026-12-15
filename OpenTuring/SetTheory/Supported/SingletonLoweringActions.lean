module
public import OpenTuring.SetTheory.Supported.SingletonLowering
public import OpenTuring.SetTheory.Supported.PreobjectActions
public import OpenTuring.SetTheory.Actions.Agreement

/-! The geometric extension acts on a supported preobject exactly as the
prescribed lower automorphism. This uses the actual represented lower graph
actions and does not require a separate choice of action values. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem ObjectSupport.actions_agree {order : DefinableGlobalWellOrder V}
    {pool types books height families object points first second : V}
    (closed : ClosedPool order pool) (index : height ∈ pool)
    (laws : LowerActionLaws pool types books height families)
    (formed : Preobject pool types height object)
    (support : ObjectSupport pool books height families object points)
    (typed : points ⊆ tokens pool height)
    (one : Automorphism pool books height first) (two : Automorphism pool books height second)
    (agree : ∀ point ∈ points, ∀ target, (⟨point,target⟩ₖ : V) ∈ first →
      (⟨point,target⟩ₖ : V) ∈ second) :
    preobjectAct families first object = preobjectAct families second object :=
  laws.action.eq_of_agree_on_support (automorphism_family closed index books) formed support typed
    ((mem_automorphisms ..).mpr one) ((mem_automorphisms ..).mpr two) agree

theorem Automorphism.raise_action_extension {order : DefinableGlobalWellOrder V}
    {pool types books old level graph source fixed marker families object : V}
    (closed : ClosedPool order pool) (oldIndex : old ∈ pool) (index : level ∈ pool)
    (ordinal : IsOrdinal level) (proper : old ≠ 0) (above : old ∈ level)
    (auto : Automorphism pool books old graph)
    (sourceClosed : ClosedTokens pool books old source) (sourceFinite : InternallyFinite source)
    (marked : ∀ token ∈ source, Marked marker token)
    (fixedClosed : ClosedTokens pool books level fixed) (fixedFinite : InternallyFinite fixed)
    (sliceFixed : Fixes graph (lowerSupportSlice pool old level fixed))
    (laws : LowerActionLaws pool types books old families) (formed : Preobject pool types old object)
    (support : ObjectSupport pool books old families object source) :
    ∃ lifted ∈ automorphisms pool books level, Fixes lifted fixed ∧
      preobjectAct families (Supported.derivative pool old level lifted) object =
        preobjectAct families graph object := by
  obtain ⟨lifted,liftedIn,fixed,agrees⟩ := auto.raise_extension_agrees closed oldIndex index ordinal proper above
    sourceClosed sourceFinite marked fixedClosed fixedFinite sliceFixed
  have higher := (mem_automorphisms ..).mp liftedIn
  exact ⟨lifted,liftedIn,fixed,support.actions_agree closed oldIndex laws formed
    (fun token member => (mem_tokens ..).mpr (sourceClosed.1 token member))
    (higher.derivative closed index ordinal above) auto
    (fun point member target => (agrees point member target).mp)⟩

end OpenTuring.SetTheory.Supported
