module
public import OpenTuring.Theory.NFU.TupleTraces
public import OpenTuring.Logic.Membership.ScopedFormula

/-! Every scoped membership formula has an actual ambient tuple trace on the
fixed graph-type domain. The existing finite-valuation semantics is reused
unchanged, and existential quantification uses the proved projection theorem. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Cantorian
open OpenTuring.Logic.Membership
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E) (cs : Axiom E)
include cs

theorem fixed_formula_trace (p : OpenTuring.Logic.Membership.Formula) {n : Nat} (bound : Bound p n) :
    model.TupleTrace n (fun args => p.evalScoped model.FixedMembership bound args) := by
  induction p generalizing n with
  | bot => exact model.tupleTrace_false n
  | mem i j =>
    exact model.tupleTrace_binary ⟨i,bound.1⟩ ⟨j,bound.2⟩
      (model.graphMembership_defined 0 1 rfl)
  | eq i j =>
    apply model.tupleTrace_congr (model.tupleTrace_binary ⟨i,bound.1⟩ ⟨j,bound.2⟩
      (R := Eq) (Definable.eq 0 1 rfl))
    intro args
    exact ⟨Subtype.ext,congrArg Subtype.val⟩
  | and p q ip iq => exact model.tupleTrace_and (ip bound.1) (iq bound.2)
  | or p q ip iq => exact model.tupleTrace_or (ip bound.1) (iq bound.2)
  | imp p q ip iq => exact model.tupleTrace_imp (ip bound.1) (iq bound.2)
  | all p ih => exact model.tupleTrace_all cs (ih bound)
  | ex p ih => exact model.tupleTrace_ex cs (ih bound)

theorem fixed_scoped_trace {n : Nat} (p : ScopedFormula n) :
    model.TupleTrace n (p.eval model.FixedMembership) := model.fixed_formula_trace cs p.formula p.bound

end OpenTuring.Theory.NFU.SetModel
