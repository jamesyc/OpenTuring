module
public import OpenTuring.SetTheory.Supported.SupportIntersection
public import OpenTuring.SetTheory.Supported.FixedTokens
public import OpenTuring.SetTheory.Hulls.FiniteIntersection

/-! Least closed finite supports for represented fixed-object predicates.
Only internally finite binary intersection is used; no closure under
arbitrary intersections of stabilizers is postulated. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions
open OpenTuring.SetTheory.Hulls

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def ClosedFiniteSupport (pool books level : V) (H : V → Prop) (points : V) : Prop :=
  ClosedTokens pool books level points ∧ InternallyFinite points ∧ Supports (automorphisms pool books level) H points

theorem closedFiniteSupport_defined (pool books level : V) {H : V → Prop}
    (defined : ℒₛₑₜ-predicate[V] H) : ℒₛₑₜ-predicate[V] (ClosedFiniteSupport pool books level H) := by
  let _ : ℒₛₑₜ-relation₄[V] (ClosedTokens : V → V → V → V → Prop) := closedTokens_defines.to_definable
  let _ : ℒₛₑₜ-predicate[V] (ClosedTokens pool books level) :=
    Language.DefinableRel₄.comp (P := ClosedTokens)
      (Language.DefinableFunction.const pool) (Language.DefinableFunction.const books)
      (Language.DefinableFunction.const level) (Language.DefinableFunction.projection 0)
  let _ := internallyFinite_defined (V := V)
  let _ := supports_defined (automorphisms pool books level) defined
  unfold ClosedFiniteSupport
  definability

theorem least_closed_support_exists {order : DefinableGlobalWellOrder V}
    {pool books level initial : V} {H : V → Prop}
    (closed : ClosedPool order pool) (index : level ∈ pool)
    (defined : ℒₛₑₜ-predicate[V] H) (subgroup : SubgroupPredicate (automorphisms pool books level) H)
    (initialGood : ClosedFiniteSupport pool books level H initial) :
    ∃ least, ClosedFiniteSupport pool books level H least ∧
      ∀ other, ClosedFiniteSupport pool books level H other → least ⊆ other := by
  let P := ClosedFiniteSupport pool books level H
  have pDefined : ℒₛₑₜ-predicate[V] P := closedFiniteSupport_defined pool books level defined
  have intersection : ∀ A B, P A → P B → P (A ∩ B) := by
    intro A B one two
    exact ⟨one.1.inter two.1, one.2.1.mono (fun _ member => (mem_inter_iff.mp member).1),
      supports_inter closed index subgroup one.1 two.1 one.2.1 two.2.1 one.2.2 two.2.2⟩
  exact ⟨intersectionCore initial P pDefined, intersectionCore_spec initialGood.2.1 P pDefined initialGood intersection⟩

theorem least_support_exists {order : DefinableGlobalWellOrder V}
    {pool books level seed : V} {H : V → Prop}
    (closed : ClosedPool order pool) (index : level ∈ pool)
    (defined : ℒₛₑₜ-predicate[V] H) (subgroup : SubgroupPredicate (automorphisms pool books level) H)
    (finite : InternallyFinite seed) (typed : seed ⊆ tokens pool level)
    (support : Supports (automorphisms pool books level) H seed) :
    ∃ least, ClosedFiniteSupport pool books level H least ∧
      ∀ other, ClosedFiniteSupport pool books level H other → least ⊆ other := by
  obtain ⟨Q, qFinite, closure, _⟩ := tokenClosure_exists closed index books finite typed
  exact least_closed_support_exists closed index defined subgroup
    ⟨closure.1, qFinite, support.mono closure.2.1⟩

theorem least_support_unique {pool books level first second : V} {H : V → Prop}
    (firstGood : ClosedFiniteSupport pool books level H first)
    (firstLeast : ∀ other, ClosedFiniteSupport pool books level H other → first ⊆ other)
    (secondGood : ClosedFiniteSupport pool books level H second)
    (secondLeast : ∀ other, ClosedFiniteSupport pool books level H other → second ⊆ other) : first = second :=
  SetTheory.subset_antisymm (firstLeast second secondGood) (secondLeast first firstGood)

end OpenTuring.SetTheory.Supported
