module
public import OpenTuring.Theory.ZF.Adapters.FoundationContext
public import OpenTuring.SetTheory.Order.Hartogs
public import Foundation.FirstOrder.SetTheory.Ordinal
public import Foundation.FirstOrder.SetTheory.FunctionSet

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.SetTheory
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.FirstOrder
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem internal_pair_iff (a b p : V) :
    OpenTuring.SetTheory.Arithmetic.Pair (fun x y : V => x ∈ y) a b p ↔ p = {a,b} := by
  constructor
  · intro h
    apply mem_ext
    intro x
    simpa using h x
  · rintro rfl
    intro x
    simp

theorem internal_orderedPair_iff (a b p : V) :
    OpenTuring.SetTheory.Arithmetic.OrderedPair (fun x y : V => x ∈ y) a b p ↔ p = ⟨a,b⟩ₖ := by
  simp only [OpenTuring.SetTheory.Arithmetic.OrderedPair, internal_pair_iff]
  simp [kpair]

theorem internal_at_iff (f x y : V) :
    OpenTuring.SetTheory.Arithmetic.At (fun x y : V => x ∈ y) f x y ↔ ⟨x,y⟩ₖ ∈ f := by
  simp only [OpenTuring.SetTheory.Arithmetic.At, internal_orderedPair_iff]
  simp

theorem context_injection_of_function {f a b : V}
    (hf : f ∈ b ^ a) (hi : Injective f) : (zfContext (V := V)).Injection a b f := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, one⟩ := exists_unique_of_mem_function hf x hx
    exact ⟨y, (internal_at_iff f x y).mpr hy,
      fun z hz => one z ((internal_at_iff f x z).mp hz)⟩
  · intro p hp
    obtain ⟨x, hx, y, hy, eq⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf p hp)
    exact ⟨x, y, hx, (internal_orderedPair_iff x y p).mpr eq⟩
  · intro x y hxy
    exact (mem_of_mem_functions hf ((internal_at_iff f x y).mp hxy)).2
  · intro x y z hx hy
    exact hi x y z ((internal_at_iff f x z).mp hx) ((internal_at_iff f y z).mp hy)

/-- Hartogs' bound in the model's own sets and ordinals. `≤#` quantifies
over internal function graphs, including in nonstandard or ill-founded models. -/
theorem exists_ordinal_not_cardLE (X : V) : ∃ α : V, IsOrdinal α ∧ ¬α ≤# X := by
  obtain ⟨α, ordinal, bound⟩ := (zfContext (V := V)).hartogs X
  have hα : IsOrdinal α := {
    transitive := ordinal.transitive
    trichotomy := fun x hx y hy => ordinal.ordered.compare x y hx hy }
  refine ⟨α, hα, ?_⟩
  rintro ⟨f, hf, hi⟩
  exact bound ⟨f, context_injection_of_function hf hi⟩

end OpenTuring.SetTheory
