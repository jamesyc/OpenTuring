module
public import OpenTuring.Arithmetic.Clock
@[expose] public section

namespace OpenTuring.Arithmetic.Machine
open OpenTuring.Machine.Packed
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- A definable step map commutes with every internally finite computation. -/
theorem clock_map {sourceFormat targetFormat : RowFormat}
    {source : Machine sourceFormat} {target : Machine targetFormat} (map : M → M)
    (defined : 𝚺ᴬ₁-Function₁ map)
    (step : ∀ x, map (tick source x) = tick target (map x)) (time start : M) :
    map (clock source time start) = clock target time (map start) := by
  induction time using ISigma1.sigma1_succ_induction with
  | zero => simp
  | succ n ih => rw [clock_succ,clock_succ,step,ih]
  | hP => definability

theorem halts_of_clock_map {sourceFormat targetFormat : RowFormat}
    {source : Machine sourceFormat} {target : Machine targetFormat} (map : M → M)
    (defined : 𝚺ᴬ₁-Function₁ map)
    (step : ∀ x, map (tick source x) = tick target (map x))
    (blank : map 0 = 0)
    (terminal : ∀ x, ¬π₁ x < (source.workingStates : M) →
      ¬π₁ (map x) < (target.workingStates : M))
    (halts : (haltsDef source).val.Evalb (![] : Fin 0 → M)) :
    (haltsDef target).val.Evalb (![] : Fin 0 → M) := by
  obtain ⟨time,stop⟩ := (haltsDef_eval source).mp halts
  apply (haltsDef_eval target).mpr
  have same := clock_map map defined step time 0
  rw [blank] at same
  exact ⟨time,same ▸ terminal _ stop⟩

end OpenTuring.Arithmetic.Machine
