module
public import OpenTuring.Theory.NFU.FixedPoints

/-! Fixed ordered pairs, finite tuple codes and homogeneous class readers.
The arity is external. A supplied tuple trace can be represented as a raw
graph type without interpreting arbitrary quantified formulas. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.Logic.FirstOrder.Internal
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

theorem graphPair_unique {a b p q : V}
    (first : Pair model.GraphMembership a b p) (second : Pair model.GraphMembership a b q) : p = q :=
  model.graphMembership_extensional
    (model.graphMembership_target ((first a).mpr (.inl rfl)))
    (model.graphMembership_target ((second a).mpr (.inl rfl)))
    (fun x => (first x).trans (second x).symm)

theorem graphOrderedPair_unique {a b p q : V}
    (first : OrderedPair model.GraphMembership a b p)
    (second : OrderedPair model.GraphMembership a b q) : p = q := by
  obtain ⟨aa,ab,single,double,pair⟩ := first
  obtain ⟨aa',ab',single',double',pair'⟩ := second
  cases model.graphPair_unique single single'
  cases model.graphPair_unique double double'
  exact model.graphPair_unique pair pair'

theorem fixedOrderedPair_exists (a b : model.FixedPoint) :
    ∃p, model.GraphFixed p ∧ OrderedPair model.GraphMembership a.val b.val p := by
  obtain ⟨aa,fixedAA,single⟩ := model.fixedPair_exists a a
  obtain ⟨ab,fixedAB,double⟩ := model.fixedPair_exists a b
  obtain ⟨p,fixedP,pair⟩ := model.fixedPair_exists ⟨aa,fixedAA⟩ ⟨ab,fixedAB⟩
  exact ⟨p,fixedP,aa,ab,single,double,pair⟩

noncomputable def fixedOrderedPair (a b : model.FixedPoint) : model.FixedPoint :=
  ⟨(model.fixedOrderedPair_exists a b).choose,(model.fixedOrderedPair_exists a b).choose_spec.1⟩

theorem fixedOrderedPair_spec (a b : model.FixedPoint) :
    OrderedPair model.GraphMembership a.val b.val (model.fixedOrderedPair a b).val :=
  (model.fixedOrderedPair_exists a b).choose_spec.2

theorem fixedOrderedPair_injective {a b c d : model.FixedPoint}
    (same : model.fixedOrderedPair a b = model.fixedOrderedPair c d) : a = c ∧ b = d := by
  have first := model.fixedOrderedPair_spec a b
  rw [same] at first
  have result := OpenTuring.Logic.FirstOrder.Internal.orderedPair_injective first (model.fixedOrderedPair_spec c d)
  exact ⟨Subtype.ext result.1,Subtype.ext result.2⟩

noncomputable def fixedTuple : (n : Nat) → (Fin n → model.FixedPoint) → model.FixedPoint
  | 0, _ => model.fixedEmpty
  | n+1, args => model.fixedOrderedPair (args 0) (fixedTuple n (fun i => args i.succ))

@[simp] theorem fixedTuple_cons {n : Nat} (x : model.FixedPoint) (args : Fin n → model.FixedPoint) :
    model.fixedTuple (n+1) (Fin.cases x args) = model.fixedOrderedPair x (model.fixedTuple n args) := rfl

def TupleTrace (n : Nat) (P : (Fin n → model.FixedPoint) → Prop) : Prop :=
  ∃source, S source ∧ ∀args, E (model.fixedTuple n args).val source ↔ P args

/-- A supplied tuple trace already suffices for representation. Constructing
such a trace for an arbitrary quantified formula is a separate theorem. -/
theorem tupleTrace_class_representation_core {n : Nat} {P : (Fin n → model.FixedPoint) → Prop}
    (trace : model.TupleTrace n P) : ∃representative, model.IsGraphType representative ∧
      ∀args, model.GraphMembership (model.fixedTuple n args).val representative ↔ P args := by
  obtain ⟨source,_,meaning⟩ := trace
  obtain ⟨representative,typeRepresentative,reading⟩ := model.graph_class_representation_of_definable
    (P := fun x => E x source) (Definable.mem_parameter 0 source)
  exact ⟨representative,typeRepresentative,fun args =>
    (reading (model.fixedTuple n args).val (model.fixedTuple n args).property).trans (meaning args)⟩

def FixedDefinable (r : model.FixedPoint → model.FixedPoint → Prop) : Prop :=
  ∃R : V → V → Prop, Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)) ∧
    ∀x y, r x y ↔ R x.val y.val

structure FixedRelation where
  holds : model.FixedPoint → model.FixedPoint → Prop
  defined : model.FixedDefinable holds

namespace FixedRelation
variable {model}

theorem ext {r s : model.FixedRelation} (same : ∀x y, r.holds x y ↔ s.holds x y) : r = s := by
  have equal : r.holds = s.holds := funext fun x => funext fun y => propext (same x y)
  cases r
  cases s
  cases equal
  rfl

end FixedRelation
end OpenTuring.Theory.NFU.SetModel
