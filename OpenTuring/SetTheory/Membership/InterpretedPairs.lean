module
public import OpenTuring.Logic.StratifiedDefinitions.Relations
public import OpenTuring.SetTheory.Membership.Context

/-! Set-operation predicates interpreted through a homogeneous relation.
These are distinct from ambient membership pairs: every displayed object has
the same relative type, including the elements and their interpreted sets. -/
@[expose] public section
namespace OpenTuring.Theory.NF.Definable
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
variable {V : Type u} {E R : V → V → Prop} [Nonempty V]

theorem interpretedPair
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    {n : Nat} {types : Fin n → Int} (x y p : Fin n)
    (same : types x = types y) (result : types p = types x) :
    Definable E types (fun args => Pair R (args x) (args y) (args p)) := by
  let inner : Fin (n+1) → Int := Fin.cases (types x) types
  have member : Definable E inner (fun args => R (args 0) (args p.succ)) :=
    relation.binaryRelation 0 p.succ result.symm
  have left : Definable E inner (fun args => args 0 = args x.succ) := Definable.eq 0 x.succ rfl
  have right : Definable E inner (fun args => args 0 = args y.succ) := Definable.eq 0 y.succ same
  exact (member.iff (left.or right)).all_first

omit [Nonempty V] in
theorem interpretedSubset
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    {n : Nat} {types : Fin n → Int} (x y : Fin n) (same : types x = types y) :
    Definable E types (fun args => Subset R (args x) (args y)) := by
  let inner : Fin (n+1) → Int := Fin.cases (types x) types
  have left : Definable E inner (fun args => R (args 0) (args x.succ)) :=
    relation.binaryRelation 0 x.succ rfl
  have right : Definable E inner (fun args => R (args 0) (args y.succ)) :=
    relation.binaryRelation 0 y.succ same
  exact (left.imp right).all_first

theorem interpretedOrderedPair
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    {n : Nat} {types : Fin n → Int} (x y p : Fin n)
    (same : types x = types y) (result : types p = types x) :
    Definable E types (fun args => OrderedPair R (args x) (args y) (args p)) := by
  let inner : Fin (n+2) → Int := Fin.cases (types x) (Fin.cases (types x) types)
  let first : Fin (n+2) := (0 : Fin (n+1)).succ
  have singleton : Definable E inner
      (fun args => Pair R (args x.succ.succ) (args x.succ.succ) (args first)) :=
    interpretedPair relation x.succ.succ x.succ.succ first rfl rfl
  have double : Definable E inner
      (fun args => Pair R (args x.succ.succ) (args y.succ.succ) (args 0)) :=
    interpretedPair relation x.succ.succ y.succ.succ 0 same rfl
  have paired : Definable E inner (fun args => Pair R (args first) (args 0) (args p.succ.succ)) :=
    interpretedPair relation first 0 p.succ.succ rfl result
  exact (singleton.and (double.and paired)).ex_first.ex_first

end OpenTuring.Theory.NF.Definable
