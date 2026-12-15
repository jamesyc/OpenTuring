module
public import OpenTuring.Theory.ZF.Adapters.ExpandedMembership
public import OpenTuring.Theory.I3.Witness
public import OpenTuring.SetTheory.Square.FromClassModel
public import OpenTuring.SetTheory.Classes.ModelLocalEvaluation

open OpenTuring.Logic.Membership

/-! Calibration of every fixed external finite-variable formula at an
arbitrary witness to the internally coded I₃ axiom in a model of ZF. -/
@[expose] public section

open OpenTuring.Theory.I3

namespace OpenTuring.Theory.I3

open OpenTuring.Logic.FirstOrder Expanded

universe u

theorem Witness.preserves_finite_formula {V : Type u} {E : V → V → Prop}
    (model : ZFModel E) {w height stage graph : V}
    (witness : Witness E w height stage graph)
    {arity : Nat} (formula : LocalFormula arity) (source target : Fin arity → V)
    (members : ∀ i, E (source i) stage)
    (mapped : ∀ i, OpenTuring.SetTheory.Arithmetic.At E graph (source i) (target i)) :
    formula.eval E (fun x => E x stage) source ↔ formula.eval E (fun x => E x stage) target :=
  (squareContext (model.operations fun _ => w) model.schemas).embedding_preserves_local_between
    witness.omega witness.setGraph formula source target members mapped

end OpenTuring.Theory.I3
