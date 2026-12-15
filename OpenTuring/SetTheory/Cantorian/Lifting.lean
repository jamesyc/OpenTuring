module
public import OpenTuring.SetTheory.Cantorian.Basic

/-! An internal graph from singleton inputs to values of a type-raising map.
Only graph semantics and elementary bijection reasoning occur here; set
existence and any Cantorian-sets axiom are separate hypotheses.
-/
@[expose] public section

namespace OpenTuring.SetTheory.Cantorian
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.Logic.FirstOrder.Internal

variable {V : Type u} {E : V → V → Prop}

/-- The internal graph that sends the singleton of `x` to `f x`, on `domain`. -/
def LiftedGraph (E : V → V → Prop) (domain : V) (f : V → V) (graph : V) : Prop :=
  ∀ p, E p graph ↔ ∃ x, E x domain ∧ ∃ singleton,
    Pair E x x singleton ∧ OrderedPair E singleton (f x) p

private theorem singleton_injective {a b singleton : V}
    (ha : Pair E a a singleton) (hb : Pair E b b singleton) : a = b :=
  ((hb a).mp ((ha a).mpr (.inl rfl))).elim id id

theorem LiftedGraph.value (pairs : Pairing E) {domain graph : V} {f : V → V}
    (spec : LiftedGraph E domain f graph) {x y : V} :
    At E graph x y ↔ ∃ a, E a domain ∧ Pair E a a x ∧ f a = y := by
  constructor
  · rintro ⟨p, member, pair⟩
    obtain ⟨a, ha, singleton, single, pair'⟩ := (spec p).mp member
    obtain ⟨rfl, same⟩ := orderedPair_injective pair pair'
    exact ⟨a, ha, single, same.symm⟩
  · rintro ⟨a, ha, single, rfl⟩
    obtain ⟨p, pair⟩ := orderedPair_exists pairs x (f a)
    exact ⟨p, (spec p).mpr ⟨a,ha,x,single,pair⟩, pair⟩

/-- A bijection on a set becomes an internal reverse singleton bijection when
its lifted graph exists. All three occurrences of “bijection” refer to that
same domain; no external inverse is substituted for an internal graph. -/
theorem LiftedGraph.bijection (extensional : Extensional E) (pairs : Pairing E)
    {domain image graph : V} {f : V → V}
    (imageSpec : SingletonImage E domain image)
    (spec : LiftedGraph E domain f graph)
    (into : ∀ a, E a domain → E (f a) domain)
    (injective : ∀ a b, E a domain → E b domain → f a = f b → a = b)
    (onto : ∀ b, E b domain → ∃ a, E a domain ∧ f a = b) :
    Bijection E image domain graph := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro x member
    obtain ⟨a, ha, single⟩ := (imageSpec x).mp member
    refine ⟨f a, (spec.value pairs).mpr ⟨a,ha,single,rfl⟩, ?_⟩
    intro y hy
    obtain ⟨b,hb,single',value⟩ := (spec.value pairs).mp hy
    have same : b = a := singleton_injective single' single
    simpa only [same] using value.symm
  · intro p member
    obtain ⟨a,ha,singleton,single,pair⟩ := (spec p).mp member
    exact ⟨singleton, f a, (imageSpec singleton).mpr ⟨a,ha,single⟩, pair⟩
  · intro x y value
    obtain ⟨a,ha,_,rfl⟩ := (spec.value pairs).mp value
    exact into a ha
  · intro x z y first second
    obtain ⟨a,ha,sa,fa⟩ := (spec.value pairs).mp first
    obtain ⟨b,hb,sb,fb⟩ := (spec.value pairs).mp second
    have same := injective a b ha hb (fa.trans fb.symm)
    subst b
    exact pair_unique extensional sa sb
  · intro y member
    obtain ⟨a,ha,value⟩ := onto y member
    obtain ⟨x,single⟩ := pairs a a
    exact ⟨x, (imageSpec x).mpr ⟨a,ha,single⟩,
      (spec.value pairs).mpr ⟨a,ha,single,value⟩⟩

end OpenTuring.SetTheory.Cantorian
