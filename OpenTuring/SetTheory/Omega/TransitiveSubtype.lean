module
public import OpenTuring.SetTheory.Omega.EndEmbedding

/-! Arithmetic absoluteness for a transitive subtype with its own ZF model structure. -/
public section
namespace OpenTuring.OmegaInterpretation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- A transitive submodel and its ambient model agree on arithmetic even
when their natural numbers are externally nonstandard. The subtype may
carry any structure that reads membership as ambient membership. -/
theorem subtype_arithmetic_iff {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {P : V → Prop} [SetStructure (Subtype P)] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (closed : ∀ ⦃a b⦄, P a → b ∈ a → P b)
    (reads : ∀ a b : Subtype P, a ∈ b ↔ a.val ∈ b.val) (φ : ArithmeticSentence) :
    (Subtype P)↓[ℒₛₑₜ] ⊧ arithmeticTranslation.translate φ ↔ V↓[ℒₛₑₜ] ⊧ arithmeticTranslation.translate φ := by
  let j : OpenTuring.SetTheory.MembershipEndEmbedding (Subtype P) V := {
    toFun := Subtype.val
    inj' := Subtype.val_injective
    mem_image := fun y x => ⟨fun h => ⟨⟨y, closed x.property h⟩, (reads _ _).mpr h, rfl⟩,
      fun ⟨z, h, eq⟩ => eq.symm ▸ (reads z x).mp h⟩ }
  exact j.arithmetic_iff φ

end OpenTuring.OmegaInterpretation
