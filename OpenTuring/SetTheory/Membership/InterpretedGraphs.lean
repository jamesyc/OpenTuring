module
public import OpenTuring.SetTheory.Membership.InterpretedPairs

/-! Reading an ordered-pair graph through a homogeneous interpreted
membership relation. The graph and its two arguments remain at one type;
no property of an NFU fixed domain is built into this operation. -/
@[expose] public section
namespace OpenTuring.Theory.NF.Definable
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
variable {V : Type u} {E R : V → V → Prop} [Nonempty V]

theorem interpretedAt
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    {n : Nat} {types : Fin n → Int} (graph x y : Fin n)
    (same : types x = types y) (result : types graph = types x) :
    Definable E types (fun args => At R (args graph) (args x) (args y)) := by
  let inner : Fin (n+1) → Int := Fin.cases (types x) types
  have paired : Definable E inner
      (fun args => OrderedPair R (args x.succ) (args y.succ) (args 0)) :=
    interpretedOrderedPair relation x.succ y.succ 0 same rfl
  have member : Definable E inner (fun args => R (args 0) (args graph.succ)) :=
    relation.binaryRelation 0 graph.succ result.symm
  exact (member.and paired).ex_first

end OpenTuring.Theory.NF.Definable
