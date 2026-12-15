module
import OpenTuring.Theory.NFU.FixedZF

/-! An independent client of the graph-type interpretation. The target is
the existing ordinary ZF axiom set, with every source premise displayed. -/
open OpenTuring.SetTheory.Membership
open OpenTuring.Theory
variable {V : Type} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : NFU.SetModel S E) (cs : OpenTuring.SetTheory.Cantorian.Axiom E)

example (infinity : AdjunctionInfinity E) : ZF.Model model.FixedMembership :=
  model.fixed_zf cs infinity

example : Schemas model.FixedMembership model.FixedDefinable := model.fixed_schemas cs

example {n : Nat} (p : OpenTuring.Logic.Membership.ScopedFormula n) :
    model.TupleTrace n (p.eval model.FixedMembership) := model.fixed_scoped_trace cs p

#print axioms OpenTuring.Theory.NFU.SetModel.fixed_zf
