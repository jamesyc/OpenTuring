module
public import OpenTuring.Theory.NFU.FixedSchemas
public import OpenTuring.Theory.NFU.GraphNaturals
public import OpenTuring.Theory.ZF.Adapters.Construction

/-! The fixed graph-type interpretation of ordinary first-order ZF.
Core NFU, adjunction Infinity, and full CS suffice. Every operation and every
schema witness is constructed in the preceding modules. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Cantorian
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E) (cs : Axiom E)
include cs

theorem fixed_zf (infinity : AdjunctionInfinity E) :
    OpenTuring.Theory.ZF.Model model.FixedMembership :=
  zf_model_of_capabilities
    (model.fixed_operations (fun source => model.graph_stable_fixed cs (source := source)))
    (model.fixed_pureSchemas cs) (model.fixed_inductive_of_adjunctionInfinity infinity)
    (model.fixed_foundation (fun source => model.graph_stable_fixed cs (source := source)))

end OpenTuring.Theory.NFU.SetModel
