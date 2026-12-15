module
import OTAxiomCheck
import OpenTuring.SetTheory.Classes.TransitiveClassBounds
import OpenTuring.SetTheory.Classes.TransitiveClassHomogeneity
import OpenTuring.SetTheory.Order.CanonicalAdmission

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax
  OpenTuring.SetTheory.Cantorian.Basic OpenTuring.SetTheory.Supported.Tower
  OpenTuring.RegisterMachine.Basic

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SquareRepresentation.SquareContext.transitiveClass_boundedRelation,
  `OpenTuring.SquareRepresentation.SquareContext.transitiveClass_graphFunction,
  `OpenTuring.SquareRepresentation.SquareContext.transitiveClass_at_iff,
  `OpenTuring.SquareRepresentation.SquareContext.transitiveClass_finiteHomogeneity_values,
  `OpenTuring.SquareRepresentation.SquareContext.transitiveClass_admittedHomogeneity_entries,
  `OpenTuring.SetTheory.Order.CanonicalAdmission.bound_defined,
  `OpenTuring.SetTheory.Order.CanonicalAdmission.named_index_of_agreement,
  `OpenTuring.SetTheory.Order.CanonicalAdmission.index_mem_of_injection]

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Order
open OpenTuring.Calculus.RelationEquations OpenTuring.SquareRepresentation

variable {A : Type u} {V : Type} {M : Algebra A} (context : SquareContext M V)
variable [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every ambient section is bounded by an actual ambient set. The inner
bound is a represented Cartesian product, not an external enumeration. -/
example (membership : ∀ x y : V, context.mem x y ↔ x ∈ y) (closed : context.ClassComprehension)
    {order : DefinableGlobalWellOrder (Subtype P)} (ladder : ClosedLadder order) (cutoff : Subtype P) :
    ∃ relation : A,
      (∀ level entry : Subtype P, context.square.rel relation level.val entry.val ↔
        entry ∈ CanonicalAdmission.bound ladder cutoff level) ∧
      ∀ level, ∃ bound, ∀ entry, context.square.rel relation level entry → context.mem entry bound := by
  obtain ⟨relation,reading,_,bounded⟩ := context.transitiveClass_boundedRelation membership closed
    (CanonicalAdmission.bound ladder cutoff) (CanonicalAdmission.bound_level_defined ladder cutoff)
  exact ⟨relation,reading,bounded⟩
