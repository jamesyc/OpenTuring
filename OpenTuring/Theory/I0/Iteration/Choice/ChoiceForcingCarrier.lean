module
public import OpenTuring.SetTheory.Choice.DependentChoice
public import OpenTuring.SetTheory.Rank.CarrierHistories

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem)

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.SetTheory.Recursion

open OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Classes (ConstructiblePoint TransitiveClass)

namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Rank (cumulativeLevel)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {base : V} [(ConstructiblePoint base)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => ConstructiblePoint base

/-- Ordinary ambient DC supplies branches inside the relative constructible
class for serial relations on the carrier. Coding the branch as a subset
of the lower rank works also for externally nonstandard natural numbers. -/
theorem carrier_pointed_choice (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (carrier : RelativeConstructible base (cumulativeLevel (γ.succ : V)))
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (Y r a : Point) (values : Y.val ⊆ cumulativeLevel (γ.succ : V))
    (bounded : r ⊆ Y ×ˢ Y) (start : a ∈ Y)
    (total : ∀ x ∈ Y, ∃ y ∈ Y, ⟨x, y⟩ₖ ∈ r) :
    ∃ c ∈ Y ^ (ω : Point), ⟨0, a⟩ₖ ∈ c ∧ ∀ n ∈ (ω : Point),
      ∀ x y, ⟨n, x⟩ₖ ∈ c → ⟨SetTheory.succ n, y⟩ₖ ∈ c → ⟨x, y⟩ₖ ∈ r := by
  have bound : r.val ⊆ Y.val ×ˢ Y.val := by
    intro p hp
    let q : Point := ⟨p, class_mem r.property hp⟩
    have found : p ∈ (Y ×ˢ Y).val := bounded q hp
    rwa [class_product_val] at found
  have serial (x : V) (hx : x ∈ Y.val) : ∃ y ∈ Y.val, ⟨x, y⟩ₖ ∈ r.val := by
    let t : Point := ⟨x, class_mem Y.property hx⟩
    obtain ⟨y, hy, edge⟩ := total t hx
    exact ⟨y.val, hy, (class_entry_iff r t y).mp edge⟩
  obtain ⟨f, fn, first, step⟩ := dc r.val Y.val a.val bound start serial
  let c : Point := ⟨f, carrier_histories_in_class γ closed carrier naturals
    (mem_function_of_mem_function_of_subset fn values)⟩
  refine ⟨c, (class_function_iff c _ Y).mpr (by simpa only [(TransitiveClass.omega_val TransitiveClass.ContainsOmega.omega_mem)] using fn),
    (class_entry_iff c 0 a).mpr ?_, fun n hn x y hx hy => (class_entry_iff r x y).mpr ?_⟩
  · simpa only [zero_def, TransitiveClass.empty_val] using first
  · have natural : n.val ∈ (ω : V) := ((TransitiveClass.omega_val (P := RelativeConstructible base) TransitiveClass.ContainsOmega.omega_mem)) ▸ (show n.val ∈ (ω : Point).val from hn)
    apply step n.val natural x.val y.val ((class_entry_iff c n x).mp hx)
    simpa only [TransitiveClass.succ_val] using (class_entry_iff c (SetTheory.succ n) y).mp hy

end OpenTuring.SetTheory.RelativeHierarchy
