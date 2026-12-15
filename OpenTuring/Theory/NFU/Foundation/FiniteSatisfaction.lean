module
public import OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.Semantics
public import OpenTuring.Theory.NFU.Foundation.ArithmeticStock

/-! The fixed bounded-satisfaction formula in the actual NFU source
language. Its numeric values lie in the same fixed-world omega as the
partition indices. This file calibrates the checker; it does not assume or
assert a finite-bank existence theorem. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.FiniteSatisfaction
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder
open OpenTuring.OmegaInterpretation
open OpenTuring.SetTheory.Membership
open GraphSyntax

def satDef : Semisentence language 2 :=
  fixedInterpretation.translate NF.FiniteAxioms.FiniteSatisfaction.satDef

def existsSatDef : Semisentence language 1 :=
  “cutoff. ∃ truth, !graphFixedDef truth ∧ !satDef truth cutoff”

def numberDef : Semisentence language 1 := fixedArithmetic.domain.sentence

def heightTerm : ArithmeticSemiterm Empty 1 :=
  NF.FiniteAxioms.Numerical.addTerm
    (NF.FiniteAxioms.Numerical.mulTerm ((10 : Nat) : ArithmeticSemiterm Empty 1) #0)
    ((16 : Nat) : ArithmeticSemiterm Empty 1)

def heightDef : Semisentence language 2 :=
  fixedInterpretation.translate (arithmeticTranslation.varEqual heightTerm)

/-- The closed source finite-bank sentence. Its definition contains the
actual checker and actual class partition formula. The separate
`Foundation.FiniteBank` module constructs its ordinary source derivation. -/
def bankSentence : Sentence language :=
  “∀ cutoff, !numberDef cutoff → ∀ height, !numberDef height →
    !heightDef height cutoff → !PartitionSyntax.partitionDef height → !existsSatDef cutoff”

variable {V : Type} [Nonempty V] [ambient : Tarski.Structure language V]
variable [Tarski.Structure.Eq language V]
variable (model : NFU.SetModel (setPredicate ambient) (membership ambient))
variable (cs : OpenTuring.SetTheory.Cantorian.Axiom (membership ambient))
variable (infinity : AdjunctionInfinity (membership ambient))

theorem sat_value (truth cutoff : model.FixedPoint) :
    letI : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
    satDef.Evalb ![truth.val,cutoff.val] ↔
      NF.FiniteAxioms.FiniteSatisfaction.Satisfied truth cutoff := by
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  exact (fixed_translate_two model NF.FiniteAxioms.FiniteSatisfaction.satDef truth cutoff).trans
    (NF.FiniteAxioms.FiniteSatisfaction.sat_value truth cutoff)

theorem existsSat_value (cutoff : model.FixedPoint) :
    letI : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
    existsSatDef.Evalb ![cutoff.val] ↔
      ∃ truth : model.FixedPoint, NF.FiniteAxioms.FiniteSatisfaction.Satisfied truth cutoff := by
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  simp [existsSatDef,graphFixed_defines model |>.iff,PartitionSyntax.exists_fixed_iff model,
    sat_value model cs infinity]

theorem sat_number_value (truth : model.FixedPoint)
    (cutoff : arithmeticTranslation.Model model.FixedPoint) :
    letI : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
    satDef.Evalb ![truth.val,cutoff.val.val] ↔
      ∀ clause, ∀ numbers : Fin 4 → arithmeticTranslation.Model model.FixedPoint,
        (∀ atom ∈ NF.FiniteAxioms.Numerical.support clause,
          atom.val numbers Empty.elim < cutoff) →
            (NF.FiniteAxioms.Syntax.body clause).Evalb
              (s := NF.FiniteAxioms.structureOf (NF.FiniteAxioms.Numerical.signature
                (NF.FiniteAxioms.FiniteSatisfaction.truthPredicate truth))) numbers := by
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  exact (fixed_translate_two model NF.FiniteAxioms.FiniteSatisfaction.satDef truth cutoff.val).trans
    (NF.FiniteAxioms.FiniteSatisfaction.sat_number_value truth cutoff)

end OpenTuring.Theory.NFU.Foundation.FiniteSatisfaction
