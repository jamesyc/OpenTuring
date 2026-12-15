module
public import OpenTuring.SetTheory.Membership.Context
public import OpenTuring.Logic.SetScope

/-! Internal injections, bijections and reversal of set graphs.

All graph witnesses belong to the supplied membership structure. Reversing
a graph is an explicit set-existence premise, not an external Lean inverse
function. The formulas and graph laws assume no particular set theory. -/
@[expose] public section

namespace OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.Logic.FirstOrder.Internal

variable {V : Type u} {E : V → V → Prop}

structure Injection (E : V → V → Prop) (source target graph : V) : Prop where
  functionOn : FunctionOn E graph source
  into : ∀ x y, At E graph x y → E y target
  unique : ∀ x y z, At E graph x z → At E graph y z → x = y

/-- A set-coded bijection with exactly the displayed domain and codomain. -/
structure Bijection (E : V → V → Prop) (source target graph : V) : Prop
    extends Injection E source target graph where
  onto : ∀ y, E y target → ∃ x, E x source ∧ At E graph x y

def Injects (E : V → V → Prop) (a b : V) : Prop :=
  ∃ graph, Injection E a b graph

/-- Equipollence is witnessed by a single internal bijection graph. -/
def Equinumerous (E : V → V → Prop) (source target : V) : Prop :=
  ∃ graph, Bijection E source target graph

theorem Equinumerous.toInjects {a b : V} (h : Equinumerous E a b) : Injects E a b := by
  obtain ⟨graph, bijection⟩ := h
  exact ⟨graph, bijection.toInjection⟩

theorem Injection.codomain_mono {source target larger graph : V}
    (h : Injection E source target graph) (included : Subset E target larger) :
    Injection E source larger graph :=
  ⟨h.functionOn, fun x y value => included y (h.into x y value), h.unique⟩

theorem Injection.mem_source {source target graph x y : V}
    (h : Injection E source target graph) (value : At E graph x y) : E x source := by
  obtain ⟨p, member, pair⟩ := value
  obtain ⟨x', y', sourceMember, pair'⟩ := h.functionOn.2 p member
  obtain ⟨rfl, rfl⟩ := orderedPair_injective pair pair'
  exact sourceMember

theorem Injection.value_unique {source target graph x y z : V}
    (h : Injection E source target graph) (first : At E graph x y)
    (second : At E graph x z) : y = z := by
  obtain ⟨value, _, unique⟩ := h.functionOn.1 x (h.mem_source first)
  exact (unique y first).trans (unique z second).symm

theorem bijection_iff {source target graph : V} :
    Bijection E source target graph ↔
      FunctionOn E graph source ∧
      (∀ x y, At E graph x y → E y target) ∧
      (∀ x z y, At E graph x y → At E graph z y → x = z) ∧
      ∀ y, E y target → ∃ x, E x source ∧ At E graph x y :=
  ⟨fun h => ⟨h.functionOn, h.into, h.unique, h.onto⟩,
    fun ⟨functionOn, into, unique, onto⟩ => ⟨⟨functionOn, into, unique⟩, onto⟩⟩

/-- `inverse` consists exactly of the reversals of the pairs in `graph`. -/
def InverseGraph (E : V → V → Prop) (graph inverse : V) : Prop :=
  ∀ p, E p inverse ↔ ∃ x y, At E graph x y ∧ OrderedPair E y x p

theorem InverseGraph.value (pairs : Pairing E) {graph inverse x y : V}
    (h : InverseGraph E graph inverse) : At E inverse x y ↔ At E graph y x := by
  constructor
  · rintro ⟨p, member, pair⟩
    obtain ⟨x', y', value, pair'⟩ := (h p).mp member
    obtain ⟨rfl, rfl⟩ := orderedPair_injective pair pair'
    exact value
  · intro value
    obtain ⟨p, pair⟩ := orderedPair_exists pairs x y
    exact ⟨p, (h p).mpr ⟨y, x, value, pair⟩, pair⟩

/-- Reversal of an internal bijection is again an internal bijection. -/
theorem Bijection.inverse (pairs : Pairing E) {source target graph inverse : V}
    (h : Bijection E source target graph) (reversal : InverseGraph E graph inverse) :
    Bijection E target source inverse := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro y member
    obtain ⟨x, _, value⟩ := h.onto y member
    refine ⟨x, (reversal.value pairs).mpr value, ?_⟩
    intro z hz
    exact h.unique z x y ((reversal.value pairs).mp hz) value
  · intro p member
    obtain ⟨x, y, value, pair⟩ := (reversal p).mp member
    exact ⟨y, x, h.into x y value, pair⟩
  · intro y x value
    exact h.toInjection.mem_source ((reversal.value pairs).mp value)
  · intro x z y first second
    exact h.toInjection.value_unique ((reversal.value pairs).mp first)
      ((reversal.value pairs).mp second)
  · intro x member
    obtain ⟨y, value, _⟩ := h.functionOn.1 x member
    exact ⟨y, h.into x y value, (reversal.value pairs).mpr value⟩

namespace GraphFormula
open OpenTuring.Logic.Membership
open UncheckedSetFormula

/-- A scoped predicate for an internal bijection. -/
def bijection (graph source target : Nat) : UncheckedSetFormula :=
  both (functionOn graph source) (both
    (every fun x => every fun y => implies (graphValue graph x y) (mem y target))
    (both
      (every fun x => every fun z => every fun y =>
        implies (graphValue graph x y) (implies (graphValue graph z y) (eq x z)))
      (eachIn target fun y => someIn source fun x => graphValue graph x y)))

theorem scope_bijection {d graph source target : Nat}
    (hg : graph < d) (hs : source < d) (ht : target < d) :
    Scoped d (bijection graph source target) := by
  simp (disch := omega) only [bijection, scope_both, scope_functionOn, scope_every,
    scope_impl, scope_graphValue, scope_mem, scope_eq, scope_eachIn, scope_someIn,
    and_self]

theorem holds_bijection {d graph source target : Nat} {env : Nat → V} {default : V}
    (hg : graph < d) (hs : source < d) (ht : target < d) :
    holds E (bijection graph source target) d env default ↔
      Bijection E (env source) (env target) (env graph) := by
  simp (disch := omega) only [bijection, holds_both, holds_functionOn, holds_every,
    holds_implies, holds_graphValue, holds_mem, holds_eq, holds_eachIn, holds_someIn,
    OpenTuring.Store.get_set, OpenTuring.Store.get_set_other]
  exact bijection_iff.symm

end GraphFormula
end OpenTuring.SetTheory.Membership
