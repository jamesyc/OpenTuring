module
public import Foundation.FirstOrder.SetTheory.TransitiveClosure
public import OpenTuring.SetTheory.Classes.RelativeConstructibleModel
public import OpenTuring.SetTheory.Classes.TransitiveClassStages

/-! Adjoining a set parameter to a relative constructible class. -/
@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Coding.FormulaWords
namespace OpenTuring.SetTheory.Classes
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Take the transitive closure so both named parameters occur in the initial stage. -/
noncomputable def extensionBase (X a : V) : V := TransitiveClosure.transClosure ({X, a} : V)
abbrev ExtendedPoint (X a : V) := ConstructiblePoint (extensionBase X a)

private theorem extension_contains {X a y : V} (hy : y ∈ ({X, a} : V)) :
    RelativeConstructible (extensionBase X a) y :=
  class_mem (base_in_class _) (TransitiveClosure.self_subset_transClosure y hy)

theorem extension_has_base (X a : V) : RelativeConstructible (extensionBase X a) X := extension_contains (by simp)
theorem extension_has_parameter (X a : V) : RelativeConstructible (extensionBase X a) a := extension_contains (by simp)

theorem extension_contains_class {X : V} (transitive : IsTransitive X) (a : V)
    {y : V} (present : RelativeConstructible X y) : RelativeConstructible (extensionBase X a) y := by
  let := class_zf (extensionBase X a)
  let B : ExtendedPoint X a := ⟨X, extension_has_base X a⟩
  exact TransitiveClass.contains_constructible B transitive (ordinal_in_class _) present

/-- Relative constructibility is idempotent at a transitive base, including in
externally ill-founded models. -/
theorem constructible_generated {X : V} (tr : IsTransitive X) (x : ConstructiblePoint X) :
    letI := class_zf X
    RelativeConstructible (⟨X, base_in_class X⟩ : ConstructiblePoint X) x := by
  let := class_zf X
  exact (TransitiveClass.constructible_iff (⟨X, base_in_class X⟩ : ConstructiblePoint X) tr
    (ordinal_in_class X) x).mpr x.property

/-- Two classes have the same powerset of a common set exactly when they
agree on which of its ambient subsets they contain. -/
theorem TransitiveClass.power_eq_iff {P Q : V → Prop} [TransitiveClass P] [TransitiveClass Q]
    [Nonempty (Subtype P)] [Nonempty (Subtype Q)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [(Subtype Q)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {X : V} (p : P X) (q : Q X) :
    (℘ (⟨X, p⟩ : Subtype P)).val = (℘ (⟨X, q⟩ : Subtype Q)).val ↔ ∀ A ⊆ X, P A ↔ Q A := by
  constructor
  · intro eq A ha
    have same := congrArg (fun S : V => A ∈ S) eq
    exact ((TransitiveClass.power_mem_iff _ A).trans (and_iff_right ha)).symm.trans
      ((Iff.of_eq same).trans ((TransitiveClass.power_mem_iff _ A).trans (and_iff_right ha)))
  · intro agrees
    apply mem_ext_iff.mpr
    intro A
    rw [TransitiveClass.power_mem_iff, TransitiveClass.power_mem_iff]
    exact and_congr_right fun sub => agrees A sub

end OpenTuring.SetTheory.Classes
