module
public import OpenTuring.Theory.ZF.Foundation.Models.Consistency
public import OpenTuring.Theory.ZF.Foundation.Models.Infinity
public import OpenTuring.Theory.ZF.Foundation.Models.Schemas

open OpenTuring.Logic.Membership
@[expose] public section
namespace OpenTuring.SetTheory.Representation.NDSemantics
open OpenTuring.Logic.Membership
open OpenTuring.Theory.ZF
open OpenTuring.Logic.Membership.Foundation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
/-- Pure source-theory calibration, with no Rosser engine or self-binding import. -/
theorem all_source_zf_axioms_valid (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
 OpenTuring.Logic.Membership.Theory.AssignmentValid OpenTuring.Theory.ZF.Axiom (fun x y : V => x ∈ y) := by
 intro p hp s
 rcases hp with hf | ⟨n, b, _, rfl⟩ | ⟨n, b, _, rfl⟩
 · exact source_fixed_valid hf s
 · exact separation_schema_valid b n s
 · exact replacement_schema_valid b n s

theorem source_zf_consistent [FFL.Entailment.Consistent (𝗭𝗙 : SetTheory)] :
 ¬ OpenTuring.Theory.ZF.Provable Formula.bot :=
 source_consistent_of_foundation_consistent all_source_zf_axioms_valid
end OpenTuring.SetTheory.Representation.NDSemantics
