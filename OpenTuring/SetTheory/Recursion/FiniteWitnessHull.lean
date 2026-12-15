module
public import OpenTuring.SetTheory.Recursion.FiniteOperationHull
public import OpenTuring.SetTheory.Coding.FormulaArguments
public import Mathlib.Tactic.FinCases

/-! Small represented hulls for finitely many uniform witness predicates.
The arguments of each predicate may be an internally finite tuple. -/
@[expose] public section

namespace OpenTuring.SetTheory.Recursion

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def FiniteWitnessClosed {n : Nat} (queries : Fin n → V → V → Prop) (hull : V) : Prop :=
  ∀ i : Fin n, ∀ args ∈ tupleUniverse hull,
    (∃ value, queries i args value) → ∃ value ∈ hull, queries i args value

theorem finite_witness_hull_exists (order : DefinableGlobalWellOrder V) {n : Nat}
    (queries : Fin n → V → V → Prop) (defined : ∀ i, ℒₛₑₜ-relation[V] (queries i))
    {seed k : V} (ordinal : IsOrdinal k) (infinite : (ω : V) ⊆ k) (seedBound : seed ≤# k) :
    ∃ hull, seed ⊆ hull ∧ hull ≤# k ∧ FiniteWitnessClosed queries hull := by
  let operations (i : Fin n) := order.select (queries i) (defined i)
  have operationDef (i : Fin n) := order.select_defined (defined i)
  obtain ⟨hull, contains, small, closed⟩ :=
    finite_operation_hull_exists order operations operationDef ordinal infinite seedBound
  refine ⟨hull, contains, small, ?_⟩
  intro i args argsIn inhabited
  exact ⟨operations i args, closed i args argsIn, order.select_spec (defined i) args inhabited⟩

theorem finite_vector_tuple {hull : V} {n : Nat} (values : Fin n → V)
    (inside : ∀ i, values i ∈ hull) :
    ∃ args ∈ tupleUniverse hull, ∀ i : Fin n, znth args (i.val : V) = values i := by
  let parameters (i : Fin n) : StagePoint hull := ⟨values i.rev, inside i.rev⟩
  obtain ⟨args, reads⟩ := matching_arguments_exist parameters
  refine ⟨args, (mem_tupleUniverse _ _).mpr
    ⟨reads.tuple.1, reads.tuple.2.1.symm ▸ ofNat_mem_ω n, reads.tuple.2.2⟩, ?_⟩
  intro i
  simpa only [Fin.rev_rev, parameters] using reads.reads i.rev

theorem FiniteWitnessClosed.request {labels n : Nat} {queries : Fin labels → V → V → Prop}
    {hull : V} (closed : FiniteWitnessClosed queries hull) (label : Fin labels)
    (values : Fin n → V) (inside : ∀ i, values i ∈ hull) (P : V → Prop)
    (reads : ∀ args, (∀ i : Fin n, znth args (i.val : V) = values i) →
      ∀ out, queries label args out ↔ P out) (inhabited : ∃ out, P out) :
    ∃ out ∈ hull, P out := by
  obtain ⟨args, argsIn, entries⟩ := finite_vector_tuple values inside
  have query : ∃ out, queries label args out :=
    inhabited.imp fun out holds => (reads args entries out).mpr holds
  obtain ⟨out, outIn, holds⟩ := closed label args argsIn query
  exact ⟨out, outIn, (reads args entries out).mp holds⟩

theorem FiniteWitnessClosed.unary {labels : Nat} {queries : Fin labels → V → V → Prop}
    {hull : V} (closed : FiniteWitnessClosed queries hull) (label : Fin labels) (f : V → V)
    (reads : ∀ args out, queries label args out ↔ out = f (znth args 0))
    {x : V} (inside : x ∈ hull) : f x ∈ hull := by
  obtain ⟨out, outIn, same⟩ := closed.request label (![x] : Fin 1 → V)
    (by intro i; fin_cases i; exact inside) (fun out => out = f x)
    (by intro args entries out
        have first : znth args 0 = x := entries 0
        rw [reads args out, first])
    ⟨f x, rfl⟩
  exact same ▸ outIn

theorem FiniteWitnessClosed.binary {labels : Nat} {queries : Fin labels → V → V → Prop}
    {hull : V} (closed : FiniteWitnessClosed queries hull) (label : Fin labels) (f : V → V → V)
    (reads : ∀ args out, queries label args out ↔ out = f (znth args 0) (znth args 1))
    {x y : V} (xIn : x ∈ hull) (yIn : y ∈ hull) : f x y ∈ hull := by
  obtain ⟨out, outIn, same⟩ := closed.request label (![x, y] : Fin 2 → V)
    (by intro i; fin_cases i; exact xIn; exact yIn) (fun out => out = f x y)
    (by intro args entries out
        have first : znth args 0 = x := entries 0
        have second : znth args 1 = y := entries 1
        rw [reads args out, first, second]) ⟨f x y, rfl⟩
  exact same ▸ outIn

end OpenTuring.SetTheory.Recursion
