module
public import OpenTuring.Theory.NFU.FixedDomain
public import OpenTuring.Theory.NFU.FixedCodes

/-! Coordinate graphs are stratified predicates on ambient objects and
identify each coordinate of a fixed tuple even against an arbitrary value. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.Logic.FirstOrder.Internal
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

def GraphCoordinate : Nat → V → V → Prop
  | 0, code, value => ∃tail, OrderedPair model.GraphMembership value tail code
  | i+1, code, value => ∃head tail, OrderedPair model.GraphMembership head tail code ∧
      GraphCoordinate i tail value

theorem graphCoordinate_formula (i : Nat) : Definable E (fun _ : Fin 2 => 0)
    (fun args => model.GraphCoordinate i (args 0) (args 1)) := by
  induction i with
  | zero =>
    exact (model.graphOrderedPair_defined (types := fun _ : Fin 3 => 0) 2 0 1 rfl rfl).ex_first
  | succ i ih =>
    have pair : Definable E (fun _ : Fin 4 => 0)
        (fun args => OrderedPair model.GraphMembership (args 1) (args 0) (args 2)) :=
      model.graphOrderedPair_defined 1 0 2 rfl rfl
    have tail : Definable E (fun _ : Fin 4 => 0)
        (fun args => model.GraphCoordinate i (args 0) (args 3)) := ih.binaryRelation 0 3 rfl
    exact (pair.and tail).ex_first.ex_first

theorem graphCoordinate_defined (i : Nat) {n : Nat} {types : Fin n → Int} (code value : Fin n)
    (same : types code = types value) :
    Definable E types (fun args => model.GraphCoordinate i (args code) (args value)) :=
  (model.graphCoordinate_formula i).binaryRelation code value same

theorem fixedTuple_coordinate {n : Nat} (args : Fin n → model.FixedPoint) (i : Fin n) (value : V) :
    model.GraphCoordinate i.val (model.fixedTuple n args).val value ↔ value = (args i).val := by
  induction n generalizing value with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      constructor
      · rintro ⟨tail,pair⟩
        exact (OpenTuring.Logic.FirstOrder.Internal.orderedPair_injective pair (model.fixedOrderedPair_spec (args 0)
          (model.fixedTuple n (fun i => args i.succ)))).1
      · intro same
        refine ⟨(model.fixedTuple n (fun i => args i.succ)).val,?_⟩
        exact same.symm ▸ model.fixedOrderedPair_spec (args 0) (model.fixedTuple n (fun i => args i.succ))
    | succ i =>
      constructor
      · rintro ⟨head,tail,pair,coordinate⟩
        have same := (OpenTuring.Logic.FirstOrder.Internal.orderedPair_injective pair (model.fixedOrderedPair_spec (args 0)
          (model.fixedTuple n (fun i => args i.succ)))).2
        rw [same] at coordinate
        exact (ih (fun i => args i.succ) i value).mp coordinate
      · intro same
        exact ⟨(args 0).val,(model.fixedTuple n (fun i => args i.succ)).val,
          model.fixedOrderedPair_spec (args 0) (model.fixedTuple n (fun i => args i.succ)),
          (ih (fun i => args i.succ) i value).mpr same⟩

end OpenTuring.Theory.NFU.SetModel
