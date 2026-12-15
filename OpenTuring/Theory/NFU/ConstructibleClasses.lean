module
public import OpenTuring.Theory.NFU.FoundationZF
public import OpenTuring.Theory.NFU.ClassRecurrence
public import OpenTuring.SetTheory.Classes.ConstructibleOrdinalClass
public import OpenTuring.SetTheory.Arithmetic.SetPrimitives

/-! Constructible finite samples in the actual fixed-type class universe.
The common bound ranges over the full internal omega, including its
externally nonstandard members. Class parameters remain in the surrounding
NFU class universe; they need not be constructible. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes
variable {V : Type} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E) (cs : OpenTuring.SetTheory.Cantorian.Axiom E)
variable (infinity : OpenTuring.SetTheory.Membership.AdjunctionInfinity E)

theorem fixed_constructible_class (base : model.FixedPoint) :
    letI := model.fixed_foundationZF cs infinity
    ∃host, (∀x, (model.fixedSquareContext cs).square.rel host x x ↔
      RelativeConstructible base x) ∧ (model.fixedSquareContext cs).OrdinalClosedClass host := by
  let := model.fixed_foundationZF cs infinity
  exact (model.fixedSquareContext cs).constructible_class (fun _ _ => Iff.rfl)
    (model.fixed_classComprehension cs) base

theorem fixed_constructible_samples_common_bound (base : model.FixedPoint)
    {e : model.FixedRelation} (unbounded : (model.fixedSquareContext cs).UnboundedOrdinalClass e) :
    letI := model.fixed_foundationZF cs infinity
    ∃host bound, (∀x, (model.fixedSquareContext cs).square.rel host x x ↔
      RelativeConstructible base x) ∧
        OpenTuring.SetTheory.Membership.Ordinal (model.fixedSquareContext cs).mem bound ∧
          ∀n, n ∈ (ω : model.FixedPoint) →
            (model.fixedSquareContext cs).HostedSamplesBelow host e n bound := by
  let := model.fixed_foundationZF cs infinity
  have omega : OpenTuring.SetTheory.Arithmetic.Omega (model.fixedSquareContext cs).mem
      (ω : model.FixedPoint) :=
    (OpenTuring.SetTheory.Arithmetic.omega_iff (ω : model.FixedPoint)).mpr rfl
  exact (model.fixedSquareContext cs).constructible_samples_common_bound
    (fun _ _ => Iff.rfl) (model.fixed_classComprehension cs) base unbounded omega

end OpenTuring.Theory.NFU.SetModel
