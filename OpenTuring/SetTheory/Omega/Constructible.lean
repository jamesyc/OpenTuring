module
public import OpenTuring.SetTheory.Classes.RelativeConstructibleFormulas
public import OpenTuring.SetTheory.Classes.TransitiveClassGraphs
public import OpenTuring.SetTheory.Classes.RelativeConstructibleModel
public import OpenTuring.SetTheory.Omega.EndEmbedding

/-! Arithmetic absoluteness between a relative constructible class and
its ambient Foundation model. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Classes (ConstructiblePoint TransitiveClass)

namespace OpenTuring.OmegaInterpretation

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder (DirectTranslation)
open OpenTuring.SetTheory.Classes

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "W" => ConstructiblePoint X
local notation "I" => arithmeticTranslation.Model W
local notation "A" => arithmeticTranslation.Model V

omit [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem class_of_nat {n : V} (hn : n ∈ (ω : V)) : RelativeConstructible X n :=
  class_mem (ordinal_in_class X (Ordinal.ω : Ordinal V)) hn

theorem lift_nat {n : V} (hn : n ∈ (ω : V)) : (⟨n, class_of_nat hn⟩ : W) ∈ (ω : W) := by
  change n ∈ (ω : W).val
  rwa [(TransitiveClass.omega_val TransitiveClass.ContainsOmega.omega_mem)]

theorem lower_nat {n : W} (h : n ∈ (ω : W)) : n.val ∈ (ω : V) := by
  change n.val ∈ (ω : W).val at h
  rwa [(TransitiveClass.omega_val TransitiveClass.ContainsOmega.omega_mem)] at h

/-- The relative constructible class is transitive, so its inclusion creates
no new members of any set in its image. -/
def constructibleInclusion : OpenTuring.SetTheory.MembershipEndEmbedding W V :=
  TransitiveClass.inclusion

theorem class_add_val (a n : W) (_ha : a ∈ (ω : W)) (hn : n ∈ (ω : W)) :
    (add a n).val = add a.val n.val :=
  constructibleInclusion.map_add a n hn

theorem class_mul_val (a n : W) (ha : a ∈ (ω : W)) (hn : n ∈ (ω : W)) :
    (mul a n).val = mul a.val n.val :=
  constructibleInclusion.map_mul a n ha hn

noncomputable abbrev constructibleNumbers : I ≃ A := constructibleInclusion.numbers

theorem class_arithmetic_iff (φ : ArithmeticSentence) :
    W↓[ℒₛₑₜ] ⊧ arithmeticTranslation.translate φ ↔ V↓[ℒₛₑₜ] ⊧ arithmeticTranslation.translate φ :=
  constructibleInclusion.arithmetic_iff φ

end OpenTuring.OmegaInterpretation
