module
public import OpenTuring.Theory.NFU.FixedRelations

/-! First-order comprehension with arbitrary represented class parameters.
The existing `RelationFormula` syntax is used unchanged. Quantifiers range
over the fixed set domain, while relation atoms range over its actual
extensional classes with homogeneous ambient readers. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cantorian
open OpenTuring.Logic.Membership
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SquareRepresentation
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E) (cs : Axiom E)

private theorem extendTuple_cons {n : Nat} (args : Fin n → model.FixedPoint) (x : model.FixedPoint) :
    ScopedFormula.extendEnv (Fin.cases x args) model.fixedEmpty =
      pushValue (ScopedFormula.extendEnv args model.fixedEmpty) x := by
  funext i
  cases i with
  | zero =>
    simp only [ScopedFormula.extendEnv, Nat.zero_lt_succ, dite_true, pushValue]
    rfl
  | succ i =>
    by_cases hi : i < n
    · simp only [ScopedFormula.extendEnv,show i+1 < n+1 from Nat.succ_lt_succ hi,
        hi,dite_true,pushValue]
      rfl
    · have outside : ¬i+1 < n+1 := by omega
      simp only [ScopedFormula.extendEnv,outside,hi,dite_false,pushValue]

include cs

theorem tupleTrace_relationFormula {A : Type v} {M : Algebra A}
    (square : SquareRepresentation M model.FixedPoint)
    (atoms : ∀a, model.FixedDefinable (square.rel a)) (p : RelationFormula A)
    {n : Nat} (bound : p.Bound n) :
    model.TupleTrace n (fun args => RelationFormula.eval square p
      (ScopedFormula.extendEnv args model.fixedEmpty)) := by
  induction p generalizing n with
  | bot => exact model.tupleTrace_false n
  | eq i j =>
    apply model.tupleTrace_congr (model.tupleTrace_binary ⟨i,bound.1⟩ ⟨j,bound.2⟩
      (R := Eq) (Definable.eq 0 1 rfl))
    intro args
    simp only [RelationFormula.eval,ScopedFormula.extendEnv,bound.1,bound.2,dite_true]
    exact ⟨Subtype.ext,congrArg Subtype.val⟩
  | atom a i j =>
    obtain ⟨R,defined,reading⟩ := atoms a
    apply model.tupleTrace_congr (model.tupleTrace_binary ⟨i,bound.1⟩ ⟨j,bound.2⟩ defined)
    intro args
    simp only [RelationFormula.eval,ScopedFormula.extendEnv,bound.1,bound.2,dite_true]
    exact (reading _ _).symm
  | and p q ip iq => exact model.tupleTrace_and (ip bound.1) (iq bound.2)
  | or p q ip iq => exact model.tupleTrace_or (ip bound.1) (iq bound.2)
  | imp p q ip iq => exact model.tupleTrace_imp (ip bound.1) (iq bound.2)
  | all p ih =>
    apply model.tupleTrace_congr (model.tupleTrace_all cs (ih bound))
    intro args
    exact forall_congr' fun x => by rw [extendTuple_cons]
  | ex p ih =>
    apply model.tupleTrace_congr (model.tupleTrace_ex cs (ih bound))
    intro args
    exact exists_congr fun x => by rw [extendTuple_cons]

theorem fixed_relationFormula_defined {A : Type v} {M : Algebra A}
    (square : SquareRepresentation M model.FixedPoint)
    (atoms : ∀a, model.FixedDefinable (square.rel a))
    {n : Nat} (p : RelationFormula A) (bound : p.Bound (n+2)) (env : Nat → model.FixedPoint) :
    model.FixedDefinable (fun x y => RelationFormula.eval square p (pushValue (pushValue env y) x)) := by
  obtain ⟨R,defined,reading⟩ := model.tupleTrace_binary_reader
    (model.tupleTrace_relationFormula cs square atoms p bound) (fun i => env i)
  refine ⟨R,defined,?_⟩
  intro x y
  apply (RelationFormula.eval_congr p bound
    (pushValue (pushValue env y) x)
    (ScopedFormula.extendEnv (Fin.cases x (Fin.cases y (fun i : Fin n => env i))) model.fixedEmpty) ?_).trans
  · exact (reading x y).symm
  · intro i hi
    rw [extendTuple_cons,extendTuple_cons]
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        exact (ScopedFormula.extendEnv_at (fun j : Fin n => env j) model.fixedEmpty
          ⟨i,by omega⟩).symm

theorem fixed_binaryFormula_defined {r : model.FixedPoint → model.FixedPoint → Prop}
    (formula : BinaryFormula (FixedRelation.square (model := model) cs) r) :
    model.FixedDefinable r := by
  obtain ⟨params,p,bound,meaning⟩ := formula
  let env : Nat → model.FixedPoint := fun i => params[i]?.getD model.fixedEmpty
  obtain ⟨R,defined,reading⟩ := model.fixed_relationFormula_defined cs
    (FixedRelation.square cs) (fun a => a.defined) p bound env
  refine ⟨R,defined,?_⟩
  intro x y
  apply (meaning x y).symm.trans
  apply (RelationFormula.eval_congr p bound (parameterEnv params x y)
    (pushValue (pushValue env y) x) ?_).trans
  · exact reading x y
  · intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        have index : i < params.length := by omega
        change params[i]?.getD x = params[i]?.getD model.fixedEmpty
        rw [List.getElem?_eq_getElem index]
        rfl

/-- The fixed set domain together with all its represented class relations
is an actual instance of the library's existing square-context contract. -/
def fixedSquareContext : SquareContext (FixedRelation.algebra (model := model) cs) model.FixedPoint where
  square := FixedRelation.square cs
  operations := model.fixed_operations (fun source => model.graph_stable_fixed cs (source := source))
  schemas := (model.fixed_schemas cs).restrict
    (fun _ => model.fixed_binaryFormula_defined cs) (fun _ => model.fixed_binaryFormula_defined cs)
  subsetRel _ _ := Iff.rfl

end OpenTuring.Theory.NFU.SetModel
