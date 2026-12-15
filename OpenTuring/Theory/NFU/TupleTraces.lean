module
public import OpenTuring.Theory.NFU.FixedTuples
public import OpenTuring.Theory.NFU.CantorianRanks

/-! Ambient sets represent predicates on finite tuples of fixed graph types.
Boolean closure uses ambient comprehension. Quantifier closure uses the proved
fixed-class projection theorem and homogeneous interpreted pair graphs. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cantorian
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

theorem tupleTrace_congr {n : Nat} {P Q : (Fin n → model.FixedPoint) → Prop}
    (trace : model.TupleTrace n P) (same : ∀args, P args ↔ Q args) : model.TupleTrace n Q := by
  obtain ⟨source,setSource,spec⟩ := trace
  exact ⟨source,setSource,fun args => (spec args).trans (same args)⟩

theorem tupleTrace_of_definable {n : Nat} {P : (Fin n → model.FixedPoint) → Prop} {Q : V → Prop}
    (defined : Definable E (fun _ : Fin 1 => 0) (fun args => Q (args 0)))
    (meaning : ∀args, Q (model.fixedTuple n args).val ↔ P args) : model.TupleTrace n P := by
  obtain ⟨source,setSource,spec⟩ := model.set_exists (P := Q) defined
  exact ⟨source,setSource,fun args => (spec _).trans (meaning args)⟩

theorem tupleTrace_false (n : Nat) : model.TupleTrace n (fun _ => False) :=
  model.tupleTrace_of_definable (Q := fun _ => False) Definable.falsity (fun _ => Iff.rfl)

theorem tupleTrace_not {n : Nat} {P : (Fin n → model.FixedPoint) → Prop}
    (trace : model.TupleTrace n P) : model.TupleTrace n (fun args => ¬P args) := by
  obtain ⟨source,_,spec⟩ := trace
  exact model.tupleTrace_of_definable (Q := fun x => ¬E x source)
    (Definable.mem_parameter 0 source).not (fun args => not_congr (spec args))

theorem tupleTrace_and {n : Nat} {P Q : (Fin n → model.FixedPoint) → Prop}
    (first : model.TupleTrace n P) (second : model.TupleTrace n Q) :
    model.TupleTrace n (fun args => P args ∧ Q args) := by
  obtain ⟨left,_,leftSpec⟩ := first
  obtain ⟨right,_,rightSpec⟩ := second
  exact model.tupleTrace_of_definable (Q := fun x => E x left ∧ E x right)
    ((Definable.mem_parameter 0 left).and (Definable.mem_parameter 0 right))
    (fun args => and_congr (leftSpec args) (rightSpec args))

theorem tupleTrace_or {n : Nat} {P Q : (Fin n → model.FixedPoint) → Prop}
    (first : model.TupleTrace n P) (second : model.TupleTrace n Q) :
    model.TupleTrace n (fun args => P args ∨ Q args) := by
  obtain ⟨left,_,leftSpec⟩ := first
  obtain ⟨right,_,rightSpec⟩ := second
  exact model.tupleTrace_of_definable (Q := fun x => E x left ∨ E x right)
    ((Definable.mem_parameter 0 left).or (Definable.mem_parameter 0 right))
    (fun args => or_congr (leftSpec args) (rightSpec args))

theorem tupleTrace_imp {n : Nat} {P Q : (Fin n → model.FixedPoint) → Prop}
    (first : model.TupleTrace n P) (second : model.TupleTrace n Q) :
    model.TupleTrace n (fun args => P args → Q args) := by
  obtain ⟨left,_,leftSpec⟩ := first
  obtain ⟨right,_,rightSpec⟩ := second
  exact model.tupleTrace_of_definable (Q := fun x => E x left → E x right)
    ((Definable.mem_parameter 0 left).imp (Definable.mem_parameter 0 right))
    (fun args => imp_congr (leftSpec args) (rightSpec args))

theorem tupleTrace_binary {n : Nat} (i j : Fin n) {R : V → V → Prop}
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1))) :
    model.TupleTrace n (fun args => R (args i).val (args j).val) := by
  have first : Definable E (fun _ : Fin 3 => 0)
      (fun args => model.GraphCoordinate i.val (args 2) (args 1)) := model.graphCoordinate_defined i.val 2 1 rfl
  have second : Definable E (fun _ : Fin 3 => 0)
      (fun args => model.GraphCoordinate j.val (args 2) (args 0)) := model.graphCoordinate_defined j.val 2 0 rfl
  have property : Definable E (fun _ : Fin 3 => 0) (fun args => R (args 1) (args 0)) :=
    relation.binaryRelation 1 0 rfl
  apply model.tupleTrace_of_definable
    (Q := fun code => ∃x y, model.GraphCoordinate i.val code x ∧ model.GraphCoordinate j.val code y ∧ R x y)
    (first.and (second.and property)).ex_first.ex_first
  intro args
  constructor
  · rintro ⟨x,y,first,second,property⟩
    rw [(model.fixedTuple_coordinate args i x).mp first,(model.fixedTuple_coordinate args j y).mp second] at property
    exact property
  · intro property
    exact ⟨(args i).val,(args j).val,(model.fixedTuple_coordinate args i _).mpr rfl,
      (model.fixedTuple_coordinate args j _).mpr rfl,property⟩

theorem tupleTrace_unary {n : Nat} (i : Fin n) {P : V → Prop}
    (defined : Definable E (fun _ : Fin 1 => 0) (fun args => P (args 0))) :
    model.TupleTrace n (fun args => P (args i).val) := by
  have coordinate : Definable E (fun _ : Fin 2 => 0)
      (fun args => model.GraphCoordinate i.val (args 1) (args 0)) := model.graphCoordinate_defined i.val 1 0 rfl
  have property : Definable E (fun _ : Fin 2 => 0) (fun args => P (args 0)) := defined.unaryPredicate 0
  apply model.tupleTrace_of_definable
    (Q := fun code => ∃x, model.GraphCoordinate i.val code x ∧ P x) (coordinate.and property).ex_first
  intro args
  constructor
  · rintro ⟨x,coordinate,property⟩
    exact (model.fixedTuple_coordinate args i x).mp coordinate ▸ property
  · intro property
    exact ⟨(args i).val,(model.fixedTuple_coordinate args i _).mpr rfl,property⟩

theorem tupleTrace_ex (cs : Axiom E) {n : Nat} {P : (Fin (n+1) → model.FixedPoint) → Prop}
    (trace : model.TupleTrace (n+1) P) :
    model.TupleTrace n (fun args => ∃x, P (Fin.cases x args)) := by
  obtain ⟨source,_,spec⟩ := trace
  let R : V → V → Prop := fun head tail => ∃pair,
    OrderedPair model.GraphMembership head tail pair ∧ E pair source
  have pair : Definable E (fun _ : Fin 3 => 0)
      (fun args => OrderedPair model.GraphMembership (args 1) (args 2) (args 0)) :=
    model.graphOrderedPair_defined 1 2 0 rfl rfl
  have represented : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)) :=
    (pair.and (Definable.mem_parameter 0 source)).ex_first
  obtain ⟨projection,setProjection,correct⟩ := model.graph_projection cs represented
  refine ⟨projection,setProjection,?_⟩
  intro args
  apply (correct (model.fixedTuple n args).val (model.fixedTuple n args).property).trans
  constructor
  · rintro ⟨head,fixedHead,pair,paired,member⟩
    let point : model.FixedPoint := ⟨head,fixedHead⟩
    have same := model.graphOrderedPair_unique paired
      (model.fixedOrderedPair_spec point (model.fixedTuple n args))
    refine ⟨point,(spec (Fin.cases point args)).mp ?_⟩
    change E (model.fixedOrderedPair point (model.fixedTuple n args)).val source
    exact same ▸ member
  · rintro ⟨point,property⟩
    have member := (spec (Fin.cases point args)).mpr property
    exact ⟨point.val,point.property,(model.fixedOrderedPair point (model.fixedTuple n args)).val,
      model.fixedOrderedPair_spec point (model.fixedTuple n args),member⟩

theorem tupleTrace_all (cs : Axiom E) {n : Nat} {P : (Fin (n+1) → model.FixedPoint) → Prop}
    (trace : model.TupleTrace (n+1) P) :
    model.TupleTrace n (fun args => ∀x, P (Fin.cases x args)) := by
  classical
  apply model.tupleTrace_congr (model.tupleTrace_not (model.tupleTrace_ex cs (model.tupleTrace_not trace)))
  intro args
  exact ⟨fun none x => Classical.byContradiction (fun no => none ⟨x,no⟩),
    fun all ⟨x,no⟩ => no (all x)⟩

end OpenTuring.Theory.NFU.SetModel
