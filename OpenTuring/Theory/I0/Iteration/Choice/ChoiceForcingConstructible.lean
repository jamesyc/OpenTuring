module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingCarrier
public import OpenTuring.SetTheory.Choice.CarrierPresentation
public import OpenTuring.SetTheory.Choice.DependentOnTuples
public import OpenTuring.SetTheory.Graphs.FiniteTupleSurjection
public import OpenTuring.SetTheory.Choice.DependentChoice

public section

open OpenTuring.SetTheory.Classes (base_in_class)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Choice

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Ordinary dependent choice holds throughout L(V_{λ+1}) at a limit
height containing the naturals. Its carrier relations have branches by
ambient DC, and its ordinal covers reduce arbitrary relations to them. -/
theorem rank_constructible_pointed (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) (carrier : X = cumulativeLevel (γ.succ : V))
    (dc : PointedDC V) : PointedDC (ConstructiblePoint X) := by
  let C := basePoint X
  have present : OpenTuring.SetTheory.Classes.RelativeConstructible X (cumulativeLevel (γ.succ : V)) := by
    rw [← carrier]
    exact base_in_class X
  have carrierDC : PointedOn C := fun r a =>
    carrier_pointed_choice γ closed present naturals dc C r a (by change X ⊆ _; rw [carrier])
  have charts := rank_carrier_presentation γ closed naturals carrier
  obtain ⟨q,fn,onto⟩ := charts.words
  exact pointed_of_tuple_choice (carrierDC.of_surjection fn onto) charts.covers

end OpenTuring.SetTheory.RelativeHierarchy
