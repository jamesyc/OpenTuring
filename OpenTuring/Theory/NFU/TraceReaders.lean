module
public import OpenTuring.Theory.NFU.FormulaTraces

/-! Read unary and binary predicates from tuple traces with any finite tail
of fixed parameters. The reading predicates remain homogeneous in their free
ambient inputs and contain the trace codes as ordinary parameters. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Cantorian
open OpenTuring.Logic.Membership
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

theorem tupleTrace_unary_reader {n : Nat} {P : (Fin (n+1) → model.FixedPoint) → Prop}
    (trace : model.TupleTrace (n+1) P) (parameters : Fin n → model.FixedPoint) :
    ∃Q : V → Prop, Definable E (fun _ : Fin 1 => 0) (fun args => Q (args 0)) ∧
      ∀x : model.FixedPoint, Q x.val ↔ P (Fin.cases x parameters) := by
  obtain ⟨source,_,spec⟩ := trace
  let suffix := model.fixedTuple n parameters
  let Q : V → Prop := fun x => ∃code,
    OrderedPair model.GraphMembership x suffix.val code ∧ E code source
  have pair : Definable E (fun _ : Fin 2 => 0) (fun args =>
      OrderedPair model.GraphMembership (args 1) suffix.val (args 0)) :=
    (model.graphOrderedPair_defined (types := fun _ : Fin 3 => 0) 2 0 1 rfl rfl).fix_first suffix.val
  refine ⟨Q,(pair.and (Definable.mem_parameter 0 source)).ex_first,?_⟩
  intro x
  constructor
  · rintro ⟨code,pair,member⟩
    have same := model.graphOrderedPair_unique pair (model.fixedOrderedPair_spec x suffix)
    apply (spec (Fin.cases x parameters)).mp
    exact same ▸ member
  · intro property
    exact ⟨(model.fixedOrderedPair x suffix).val,model.fixedOrderedPair_spec x suffix,
      by simpa only [fixedTuple, Fin.cases_zero, Fin.cases_succ] using
        (spec (Fin.cases x parameters)).mpr property⟩

theorem tupleTrace_binary_reader {n : Nat} {P : (Fin (n+2) → model.FixedPoint) → Prop}
    (trace : model.TupleTrace (n+2) P) (parameters : Fin n → model.FixedPoint) :
    ∃R : V → V → Prop, Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)) ∧
      ∀x y : model.FixedPoint, R x.val y.val ↔ P (Fin.cases x (Fin.cases y parameters)) := by
  obtain ⟨source,_,spec⟩ := trace
  let suffix := model.fixedTuple n parameters
  let R : V → V → Prop := fun x y => ∃tail code,
    OrderedPair model.GraphMembership y suffix.val tail ∧
      OrderedPair model.GraphMembership x tail code ∧ E code source
  have first : Definable E (fun _ : Fin 4 => 0) (fun args =>
      OrderedPair model.GraphMembership (args 3) suffix.val (args 1)) :=
    (model.graphOrderedPair_defined (types := fun _ : Fin 5 => 0) 4 0 2 rfl rfl).fix_first suffix.val
  have second : Definable E (fun _ : Fin 4 => 0) (fun args =>
      OrderedPair model.GraphMembership (args 2) (args 1) (args 0)) :=
    model.graphOrderedPair_defined 2 1 0 rfl rfl
  refine ⟨R,(first.and (second.and (Definable.mem_parameter 0 source))).ex_first.ex_first,?_⟩
  intro x y
  constructor
  · rintro ⟨tail,code,first,second,member⟩
    have tailSame := model.graphOrderedPair_unique first (model.fixedOrderedPair_spec y suffix)
    rw [tailSame] at second
    have codeSame := model.graphOrderedPair_unique second
      (model.fixedOrderedPair_spec x (model.fixedOrderedPair y suffix))
    apply (spec (Fin.cases x (Fin.cases y parameters))).mp
    exact codeSame ▸ member
  · intro property
    exact ⟨(model.fixedOrderedPair y suffix).val,
      (model.fixedOrderedPair x (model.fixedOrderedPair y suffix)).val,
      model.fixedOrderedPair_spec y suffix,model.fixedOrderedPair_spec x (model.fixedOrderedPair y suffix),
      by simpa only [fixedTuple, Fin.cases_zero, Fin.cases_succ] using
        (spec (Fin.cases x (Fin.cases y parameters))).mpr property⟩

theorem fixed_formula_defined (cs : Axiom E) {n : Nat}
    (p : ScopedFormula (n+2)) (parameters : Fin n → model.FixedPoint) :
    model.FixedDefinable (fun x y => p.eval model.FixedMembership (Fin.cases x (Fin.cases y parameters))) := by
  obtain ⟨R,defined,meaning⟩ := model.tupleTrace_binary_reader (model.fixed_scoped_trace cs p) parameters
  exact ⟨R,defined,fun x y => (meaning x y).symm⟩

end OpenTuring.Theory.NFU.SetModel
