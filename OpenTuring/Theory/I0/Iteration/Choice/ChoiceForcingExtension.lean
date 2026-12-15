module
public import OpenTuring.SetTheory.Choice.CarrierPresentation
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingAgreement
public import OpenTuring.SetTheory.Choice.AdjoinedStageCover

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible formulaRecordTuples)

open OpenTuring.SetTheory.Recursion

open OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Choice (OrdinalCover)

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf TransitiveClass)

namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.FormulaWords (tupleUniverse)

open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Choice

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Adjoining a set of old constructible elements preserves the carrier
presentation. Neither subset agreement nor a choice principle is needed. -/
theorem extension_carrier_presentation {X h : V} (transitive : IsTransitive X)
    (members : ∀ p ∈ h, RelativeConstructible X p)
    (old : letI := class_zf X; CarrierPresentation (basePoint X)) :
    letI := class_zf (extensionBase X h)
    CarrierPresentation (⟨X,extension_has_base X h⟩ : ExtendedPoint X h) := by
  letI := class_zf X
  letI := class_zf (extensionBase X h)
  let C := basePoint X
  let D : ExtendedPoint X h := ⟨X,extension_has_base X h⟩
  let lift (t : ConstructiblePoint X) : ExtendedPoint X h := ⟨t.val,extension_contains_class transitive h t.property⟩
  obtain ⟨a,ha⟩ := old.populated.nonempty
  have populated : IsNonempty D := ⟨lift a,ha⟩
  have carry {S : ConstructiblePoint X} {T : ExtendedPoint X h} (same : S.val = T.val)
      {q : ConstructiblePoint X} (fn : q ∈ S ^ C) (onto : range q = S) :
      lift q ∈ T ^ D ∧ range (lift q) = T := by
    have raw := (class_function_iff q C S).mp fn
    rw [same] at raw
    refine ⟨(class_function_iff (lift q) D T).mpr raw,Subtype.ext ?_⟩
    rw [class_range_val]
    exact (class_range_val q).symm.trans ((congrArg Subtype.val onto).trans same)
  obtain ⟨q,qf,qo⟩ := old.square
  obtain ⟨t,tf,to'⟩ := old.words
  obtain ⟨sq,so⟩ := carry (S := C ×ˢ C) (T := D ×ˢ D) (by rw [class_product_val,class_product_val]; rfl) qf qo
  obtain ⟨tup,tupleOnto⟩ := carry (S := tupleUniverse C) (T := tupleUniverse D) (by rw [class_tuple_universe_val,class_tuple_universe_val]; rfl) tf to'
  have code : formulaRecordTuples (ExtendedPoint X h) ⊆ D := (TransitiveClass.subset_iff _ _).mpr (by
    rw [class_formula_record_tuples_val,← class_formula_record_tuples_val X]
    exact (TransitiveClass.subset_iff _ _).mp old.records)
  have init := extension_initial_cover transitive members old.covers ⟨a.val,ha⟩
  exact ⟨populated,code,⟨_,sq,so⟩,⟨_,tup,tupleOnto⟩,sets_covered_from_charts D populated code sq so
    ((OrdinalCover.carrier D).comp tup tupleOnto) init⟩

theorem extension_pointed_of_agreement {X h : V} (transitive : IsTransitive X)
    (members : ∀ p ∈ h, RelativeConstructible X p)
    (agree : ∀ a ⊆ X, RelativeConstructible (extensionBase X h) a → RelativeConstructible X a)
    (old : letI := class_zf X; CarrierPresentation (basePoint X))
    (dc : letI := class_zf X; PointedDC (ConstructiblePoint X)) :
    letI := class_zf (extensionBase X h); PointedDC (ExtendedPoint X h) := by
  letI := class_zf X
  letI := class_zf (extensionBase X h)
  have charts := extension_carrier_presentation transitive members old
  obtain ⟨q,qf,qo⟩ := old.square
  obtain ⟨t,tf,to'⟩ := charts.words
  have carrierDC := extension_carrier_choice transitive agree dc qf qo
  exact pointed_of_tuple_choice (carrierDC.of_surjection tf to') charts.covers

end OpenTuring.SetTheory.RelativeHierarchy
