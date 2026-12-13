module
public import OpenTuring.SetTheory.Classes.Subclass
public import OpenTuring.SetTheory.Choice.EndEmbedding
public import OpenTuring.SetTheory.Classes.Coded.BoundedPreimage
public import OpenTuring.SetTheory.Choice.DependentOnTuples
public import OpenTuring.SetTheory.Graphs.FiniteTupleSurjection
public import OpenTuring.SetTheory.Choice.DependentChoice
public import OpenTuring.SetTheory.Classes.Coded.Extension

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.SetTheory.RelativeHierarchy
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Choice OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {X h : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [(ExtendedPoint X h)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Old" => ConstructiblePoint X
local notation "New" => ExtendedPoint X h

attribute [local irreducible] RelativeConstructible extensionBase

set_option maxHeartbeats 600000 in
/-- Agreement on carrier subsets and an old chart for pairs allow DC on
carrier relations to pass to the extension. The branch is produced by
DC in the old model on its own ω. -/
theorem extension_carrier_choice (transitive : IsTransitive X)
    (agree : ∀ a ⊆ X, RelativeConstructible (extensionBase X h) a → RelativeConstructible X a)
    (dc : PointedDC Old) {q : Old} (map : q ∈ (basePoint X ×ˢ basePoint X) ^ basePoint X)
    (onto : range q = basePoint X ×ˢ basePoint X) :
    PointedOn (⟨X,extension_has_base X h⟩ : New) := by
  let inc : ∀ ⦃a : V⦄, RelativeConstructible X a → RelativeConstructible (extensionBase X h) a :=
    fun {_} => extension_contains_class transitive h
  let C := basePoint X
  let j : OpenTuring.SetTheory.MembershipEndEmbedding Old New :=
    OpenTuring.SetTheory.Classes.TransitiveClass.subclassEmbedding inc
  have subsets : j.PreservesSubsets C :=
    (OpenTuring.SetTheory.Classes.TransitiveClass.subclass_preservesSubsets_iff inc C).mpr agree
  have pairSubsets : j.PreservesSubsets (C ×ˢ C) :=
    OpenTuring.SetTheory.MembershipEndEmbedding.PreservesSubsets.of_surjection j subsets map onto
  have oldDC : OpenTuring.SetTheory.Choice.PointedOn C := fun r => dc r C
  change OpenTuring.SetTheory.Choice.PointedOn (j.toEmbedding C)
  exact j.map_pointedOn pairSubsets oldDC

end OpenTuring.SetTheory.RelativeHierarchy
