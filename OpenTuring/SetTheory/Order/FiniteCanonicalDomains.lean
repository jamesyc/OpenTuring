module
public import OpenTuring.SetTheory.Order.CanonicalEnumerationBounds
public import OpenTuring.SetTheory.Order.FiniteBackwardInduction

/-! Canonical enumeration domains are constant along an internally
finite definable family of successively equinumerous sets. A single
represented injection therefore bounds all indices in the family. -/
@[expose] public section
namespace OpenTuring.SetTheory.Order.CanonicalEnumeration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (order : DefinableGlobalWellOrder V)

theorem finite_domain_terminal (family : V → V) (defined : ℒₛₑₜ-function₁[V] family)
    {last : V} (natural : last ∈ (ω : V))
    (successive : ∀ index ∈ last, domain order (family index) = domain order (family (succ index))) :
    ∀ index ∈ succ last, domain order (family index) = domain order (family last) := by
  let _ := defined
  let _ := domain_defined order
  exact finite_backward_induction (by definability) natural rfl
    (fun index inside induction => (successive index inside).trans induction)

theorem finite_domain_constant (family : V → V) (defined : ℒₛₑₜ-function₁[V] family)
    {last : V} (natural : last ∈ (ω : V))
    (successive : ∀ index ∈ last, domain order (family index) = domain order (family (succ index)))
    {first second : V} (firstIn : first ∈ succ last) (secondIn : second ∈ succ last) :
    domain order (family first) = domain order (family second) :=
  (finite_domain_terminal order family defined natural successive first firstIn).trans
    (finite_domain_terminal order family defined natural successive second secondIn).symm

theorem finite_domain_bounded (family : V → V) (defined : ℒₛₑₜ-function₁[V] family)
    {last witness upper : V} (natural : last ∈ (ω : V))
    (successive : ∀ index ∈ last, domain order (family index) = domain order (family (succ index)))
    (witnessIn : witness ∈ succ last) (injection : family witness ≤# upper)
    {index : V} (inside : index ∈ succ last) :
    domain order (family index) ⊆ order.subsetPredecessorBound upper := by
  rw [finite_domain_constant order family defined natural successive inside witnessIn]
  exact domain_bounded_of_injection order injection

theorem finite_index_bounded (family : V → V) (defined : ℒₛₑₜ-function₁[V] family)
    {last witness upper : V} (natural : last ∈ (ω : V))
    (successive : ∀ index ∈ last, domain order (family index) = domain order (family (succ index)))
    (witnessIn : witness ∈ succ last) (injection : family witness ≤# upper)
    {index object : V} (inside : index ∈ succ last) (member : object ∈ family index) :
    CanonicalEnumeration.index order (family index) object ∈ order.subsetPredecessorBound upper :=
  finite_domain_bounded order family defined natural successive witnessIn injection inside _ (index_mem order member)

end OpenTuring.SetTheory.Order.CanonicalEnumeration
