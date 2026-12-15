module
public import OpenTuring.SetTheory.Supported.InverseRelation
public import OpenTuring.SetTheory.Supported.LiteralDecoderBounds

/-! Actual witnesses and strict label descent for two consecutive inverse
steps. These are the hypotheses required by internal finite-chain induction. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

def literalMemberDef : SetTheorySemisentence 3 :=
  f“pool object label. label ∈ pool ∧ !Pool.isLabelDef label ∧
    !literalDef pool label ∈ !kpair.π₂.dfn object”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def LiteralMember (pool object label : V) : Prop :=
  label ∈ Pool.labels pool ∧ literal pool label ∈ kpair.π₂ object

theorem literalMember_defines : ℒₛₑₜ-relation₃[V] (LiteralMember : V → V → V → Prop) via literalMemberDef :=
  .mk fun v => by
    simp [literalMemberDef, Pool.isLabel_defines.iff, literal_defines.iff,
      kpair.π₂.defined.iff, LiteralMember, Pool.mem_labels, and_assoc]

theorem literalMember_defined (pool : V) : ℒₛₑₜ-relation[V] (LiteralMember pool) :=
  Language.DefinableRel₃.comp (P := LiteralMember) (hP := literalMember_defines.to_definable)
    (Language.DefinableFunction.const pool) (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1)

theorem Inverse.literalWitness {pool types books decoders height current previous : V}
    (step : Inverse pool types books decoders height current previous) : ∃ label, LiteralMember pool current label := by
  obtain ⟨object, objectIn⟩ := ne_empty_iff_isNonempty.mp step.source_nonempty
  obtain ⟨label, chosen, same⟩ := mem_alternate.mp (step.specification ▸ objectIn)
  exact ⟨label, chosen.1, same ▸ objectIn⟩

theorem Inverse.literalDescent {order : DefinableGlobalWellOrder V}
    {pool types books decoders actions height current previous earlier label : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (heightOrdinal : IsOrdinal height)
    (decoding : ∀ level ∈ height, Decoding pool books level (typeAt pool types level) (value decoders level))
    (equivariance : ∀ level ∈ height, level ≠ 0 → ∀ graph ∈ automorphisms pool books level,
      DecodingCommutes pool books level (value decoders level) graph (value (value actions level) graph))
    (raw : ∀ level ∈ height, level ≠ 0 → ∀ graph ∈ automorphisms pool books level,
      value (value (value actions level) graph) 0 = atomDerivative pool level graph)
    (one : Inverse pool types books decoders height current previous)
    (two : Inverse pool types books decoders height previous earlier)
    (witness : LiteralMember pool current label) :
    ∃ lower, LiteralMember pool previous lower ∧ order.relation lower label := by
  obtain ⟨parent, parentChosen, sameLiteral⟩ := mem_alternate.mp (one.specification ▸ witness.2)
  have parentEq := literal_injective closed witness.1 parentChosen.1 sameLiteral
  have chosen : ChosenLabel pool books (value decoders (kpair.π₁ previous))
      (kpair.π₁ previous) (kpair.π₁ current) (kpair.π₂ previous) label := parentEq.symm ▸ parentChosen
  obtain ⟨object, objectIn, entry⟩ := chosen.2.2.2
  obtain ⟨lower, lowerChosen, lowerLiteral⟩ := mem_alternate.mp (two.specification ▸ objectIn)
  have lowerWitness : LiteralMember pool previous lower := ⟨lowerChosen.1, lowerLiteral ▸ objectIn⟩
  have previousTyped := one.target.2.2 one.target_nonempty
  have previousProper : kpair.π₁ previous ≠ 0 := two.2.2.1
  have previousOrdinal : IsOrdinal (kpair.π₁ previous) := by
    let _ := heightOrdinal
    exact IsOrdinal.of_mem previousTyped.1
  have slotDescriptor := chosen.2.2.1
  have decoderEntry :
      (⟨(⟨kpair.π₁ (Pool.slot label), kpair.π₂ (Pool.slot label)⟩ₖ : V), literal pool lower⟩ₖ : V) ∈
        value decoders (kpair.π₁ previous) := by
    rw [← slotDescriptor.1, ← lowerLiteral]
    exact entry
  refine ⟨lower, lowerWitness, ?_⟩
  exact decoded_literal_before_label closed (closed.transitive.transitive _ heightIn _ previousTyped.1)
    previousOrdinal previousProper (decoding _ previousTyped.1)
    (equivariance _ previousTyped.1 previousProper) (raw _ previousTyped.1 previousProper)
    slotDescriptor.2 lowerChosen.1 decoderEntry ((Pool.mem_labels ..).mp witness.1).2 slotDescriptor.1

end OpenTuring.SetTheory.Supported
