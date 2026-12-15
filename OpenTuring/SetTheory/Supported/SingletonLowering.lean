module
public import OpenTuring.SetTheory.Supported.SingletonLoweringExtension

/-! The three-level extension used by singleton lowering. A support raised
from a proper lower level has a finite marked dependency closure. Every
middle-level automorphism fixing the indicated slice of a higher support
can therefore be realized, on that whole closure, by a higher automorphism
fixing the higher support. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem singleton_support_extension {order : DefinableGlobalWellOrder V}
    {pool books low middle high source fixed graph : V} (closed : ClosedPool order pool)
    (middleIndex : middle ∈ pool) (highIndex : high ∈ pool)
    (middleOrdinal : IsOrdinal middle) (highOrdinal : IsOrdinal high)
    (proper : low ≠ 0) (first : low ∈ middle) (second : middle ∈ high)
    (sourceFinite : InternallyFinite source) (sourceTyped : source ⊆ tokens pool low)
    (fixedClosed : ClosedTokens pool books high fixed) (fixedFinite : InternallyFinite fixed)
    (auto : Automorphism pool books middle graph)
    (sliceFixed : Fixes graph (lowerSupportSlice pool middle high fixed)) :
    ∃ closure, InternallyFinite closure ∧
      TokenClosure pool books middle (raiseSupport pool low middle source) closure ∧ closure ∈ pool ∧
      ∃ lifted ∈ automorphisms pool books high, Fixes lifted fixed ∧
        ∀ point ∈ closure, ∀ target,
          (⟨point,target⟩ₖ : V) ∈ derivative pool middle high lifted ↔
            (⟨point,target⟩ₖ : V) ∈ graph := by
  obtain ⟨closure,finite,generated,closureIn⟩ := tokenClosure_exists closed middleIndex books
    (raiseSupport_finite closed middleIndex middleOrdinal first sourceFinite sourceTyped)
    (raiseSupport_typed closed middleIndex middleOrdinal first)
  have marked := raised_closure_marked closed middleIndex middleOrdinal proper first
    sourceFinite sourceTyped generated
  have middleProper : middle ≠ 0 := by
    intro same
    exact not_mem_empty (by simpa only [same,zero_def] using first)
  exact ⟨closure,finite,generated,closureIn,
    auto.raise_extension_agrees closed middleIndex highIndex highOrdinal middleProper second
      generated.1 finite marked fixedClosed fixedFinite sliceFixed⟩

end OpenTuring.SetTheory.Supported
