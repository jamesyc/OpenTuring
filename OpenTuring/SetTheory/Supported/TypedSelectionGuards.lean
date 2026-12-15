module
public import OpenTuring.SetTheory.Order.DefaultSelection
public import OpenTuring.SetTheory.Recursion.DefinableConditionals

/-! A total definable fallback into a represented nonempty domain. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

open Classical in
noncomputable def boundedFallback (order : DefinableGlobalWellOrder V) (domain candidate : V) : V :=
  if candidate ∈ domain then candidate else order.leastMember domain

theorem boundedFallback_defined (order : DefinableGlobalWellOrder V) :
    ℒₛₑₜ-function₂[V] (boundedFallback order) := by
  classical
  unfold boundedFallback
  apply conditional_defined
  · definability
  · exact Language.DefinableFunction.projection 1
  · exact Language.DefinableFunction₁.comp (hF := order.leastMember_defined)
      (Language.DefinableFunction.projection 0)

theorem boundedFallback_of_mem (order : DefinableGlobalWellOrder V) {domain candidate : V}
    (inside : candidate ∈ domain) : boundedFallback order domain candidate = candidate := by
  simp only [boundedFallback,inside,ite_true]

theorem boundedFallback_mem (order : DefinableGlobalWellOrder V) {domain : V}
    (nonempty : ∃ object, object ∈ domain) (candidate : V) : boundedFallback order domain candidate ∈ domain := by
  classical
  by_cases inside : candidate ∈ domain
  · simp only [boundedFallback,inside,ite_true]
  · simpa only [boundedFallback,inside,ite_false] using order.leastMember_mem nonempty

theorem boundedFallback_of_not_mem (order : DefinableGlobalWellOrder V) {domain candidate : V}
    (outside : candidate ∉ domain) : boundedFallback order domain candidate = order.leastMember domain := by
  simp only [boundedFallback,outside,ite_false]

end OpenTuring.SetTheory.Supported
