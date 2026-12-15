module
import OTAxiomCheck
import OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.TransitiveClass

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NFU.Syntax OpenTuring.SetTheory.Cantorian.Basic
  OpenTuring.SetTheory.Supported.Tower OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SetTheory.MembershipEndEmbedding.numbers_natCast,
  `OpenTuring.SetTheory.MembershipEndEmbedding.numbers_affine,
  `OpenTuring.SetTheory.MembershipEndEmbedding.numbers_term,
  `OpenTuring.SetTheory.MembershipEndEmbedding.numbers_term_member_iff,
  `OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.clause_endEmbedding_iff,
  `OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.satisfied_endEmbedding_iff,
  `OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.satDef_endEmbedding_iff,
  `OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.satisfied_transitiveClass_iff,
  `OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.satDef_transitiveClass_iff]

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes
open OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The actual inner-model witness becomes the ambient witness. No
enumeration of the cutoff or of the numeric assignments is supplied. -/
example (cutoff : Subtype P) (witness : ∃ truth : Subtype P, Satisfied truth cutoff) :
    ∃ truth : V, Satisfied truth cutoff.val := by
  obtain ⟨truth,holds⟩ := witness
  exact ⟨truth.val,(satisfied_transitiveClass_iff truth cutoff).mp holds⟩
