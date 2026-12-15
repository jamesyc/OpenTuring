module
public import OpenTuring.Theory.NFU.Foundation.HeightBridge
public import OpenTuring.Theory.NFU.Foundation.PartitionSemantics

/-! Semantic closure of the bounded finite-bank sentence. The source
formula quantifies over the whole interpreted omega. This bridge reduces
its validity to bounded satisfaction in the same fixed-point model, with
the exact polynomial partition height. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.FiniteSatisfaction
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open OpenTuring.OmegaInterpretation
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [Nonempty V] [ambient : Tarski.Structure language V]
variable [Tarski.Structure.Eq language V]
variable (model : NFU.SetModel (setPredicate ambient) (membership ambient))
variable (cs : OpenTuring.SetTheory.Cantorian.Axiom (membership ambient))
variable (infinity : OpenTuring.SetTheory.Membership.AdjunctionInfinity (membership ambient))

omit [Tarski.Structure.Eq language V] in
theorem height_term_value :
    letI : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
    ∀ cutoff : arithmeticTranslation.Model model.FixedPoint,
      heightTerm.val ![cutoff] Empty.elim = 10*cutoff+16 := by
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  intro cutoff
  simp [heightTerm,numeral_eq_natCast]

theorem bank_valid_of_satisfaction
    (satisfaction :
      letI : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
      ∀ cutoff : arithmeticTranslation.Model model.FixedPoint,
        (model.fixedSquareContext cs).PartitionProperty (10*cutoff+16).val →
        ∃ truth : model.FixedPoint, NF.FiniteAxioms.FiniteSatisfaction.Satisfied truth cutoff.val) :
    V↓[language] ⊧ bankSentence := by
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have result : ∀ cutoff : V,
      numberDef.Evalb ![cutoff] → ∀ height : V, numberDef.Evalb ![height] →
      heightDef.Evalb ![height,cutoff] → PartitionSyntax.partitionDef.Evalb ![height] →
        existsSatDef.Evalb ![cutoff] := by
    intro cutoff cutoffIn height heightIn same partition
    obtain ⟨cutoff,rfl⟩ := HeightBridge.number_has_number model cs infinity cutoff cutoffIn
    obtain ⟨height,rfl⟩ := HeightBridge.number_has_number model cs infinity height heightIn
    have value : height.val.val = (10*cutoff+16).val.val := by
      simpa only [height_term_value model cs infinity] using
        (HeightBridge.height_value model cutoff height).mp same
    have fixedValue : height.val = (10*cutoff+16).val := Subtype.ext value
    have actual := (PartitionSyntax.partition_value model cs infinity height.val).mp partition
    rw [fixedValue] at actual
    exact (existsSat_value model cs infinity cutoff.val).mpr (satisfaction cutoff actual)
  simpa [bankSentence,models_iff,Matrix.comp_vecCons''] using result

end OpenTuring.Theory.NFU.Foundation.FiniteSatisfaction
