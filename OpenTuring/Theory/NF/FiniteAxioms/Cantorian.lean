module
public import OpenTuring.Theory.NF.FiniteAxioms.Core
public import OpenTuring.SetTheory.Cantorian.Basic

/-! The eighteen optional Cantorian clauses of the forty-clause theory.
Their interpretation uses only the extensional finite NF basis; all
singleton-image and canonical singleton-graph witnesses are actual objects
of the quotient. The pure NF core has no dependency on this extension. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cantorian
open OpenTuring.Logic.FirstOrder.Internal

namespace Signature
variable {A : Type u} (s : Signature A)
abbrev graph (x y : A) := s.function OperationTag.graph x y
abbrev frame (x : A) := s.pair x (s.singletonImage x)
abbrev flag (index : Fin 3) (f x : A) := s.member f (s.function (OperationTag.flag index) f (s.frame x))
abbrev argument0 (f x : A) := s.function OperationTag.argument0 f (s.frame x)
abbrev singleton0 (f x : A) := s.function OperationTag.singleton0 f (s.frame x)
abbrev argument1 (f x : A) := s.function OperationTag.argument1 f (s.frame x)
abbrev singleton1 (f x : A) := s.function OperationTag.singleton1 f (s.frame x)
abbrev argument2 (f x : A) := s.function OperationTag.argument2 f (s.frame x)
abbrev singleton2 (f x : A) := s.function OperationTag.singleton2 f (s.frame x)
abbrev flags (f x : A) := s.flag 0 f x ∧ s.flag 1 f x ∧ s.flag 2 f x
end Signature

structure CantorianLaws {A : Type u} (s : Signature A) : Prop where
  u1a : ∀ x y, s.member y (s.singletonImage x) → s.equal y (s.singleton (s.extract y))
  u1b : ∀ x y, s.member y (s.singletonImage x) → s.member (s.extract y) x
  u2 : ∀ x a, s.member a x → s.member (s.singleton a) (s.singletonImage x)
  k1a : ∀ f x, ¬s.flag 0 f x → s.member (s.argument0 f x) x
  k1b : ∀ f x y, ¬s.flag 0 f x ∧ s.member y x → ¬s.member (s.pair (s.argument0 f x) (s.singleton y)) f
  k2a : ∀ f x, ¬s.flag 1 f x → s.member (s.singleton0 f x) (s.singletonImage x)
  k2b : ∀ f x a, ¬s.flag 1 f x ∧ s.member a x → ¬s.member (s.pair a (s.singleton0 f x)) f
  k3a : ∀ f x, ¬s.flag 2 f x → s.member (s.argument1 f x) x
  k3c : ∀ f x, ¬s.flag 2 f x → s.member (s.argument2 f x) x
  k3s : ∀ f x, ¬s.flag 2 f x → s.member (s.singleton1 f x) (s.singletonImage x)
  k3t : ∀ f x, ¬s.flag 2 f x → s.member (s.singleton2 f x) (s.singletonImage x)
  k3p : ∀ f x, ¬s.flag 2 f x → s.member (s.pair (s.argument1 f x) (s.singleton1 f x)) f
  k3q : ∀ f x, ¬s.flag 2 f x → s.member (s.pair (s.argument2 f x) (s.singleton2 f x)) f
  k3o : ∀ f x, ¬s.flag 2 f x ∧ ¬s.equal (s.argument1 f x) (s.argument2 f x) → s.equal (s.singleton1 f x) (s.singleton2 f x)
  k3n : ∀ f x, ¬s.flag 2 f x ∧ s.equal (s.argument1 f x) (s.argument2 f x) → ¬s.equal (s.singleton1 f x) (s.singleton2 f x)
  c1 : ∀ f x a, s.flags f x ∧ s.member a x → s.member (s.pair a (s.singleton a)) (s.graph x (s.singletonImage x))
  c2 : ∀ f x p, s.flags f x ∧ s.member p (s.graph x (s.singletonImage x)) → s.member (s.first p) x
  c3 : ∀ f x p, s.flags f x ∧ s.member p (s.graph x (s.singletonImage x)) → s.equal p (s.pair (s.first p) (s.singleton (s.first p)))

namespace CoreLaws
variable {A : Type u} {s : Signature A} (core : CoreLaws s)

theorem at_inj (graph x y : A) :
    At core.membership (core.inj graph) (core.inj x) (core.inj y) ↔ s.member (s.pair x y) graph := by
  constructor
  · rintro ⟨p, member, shape⟩
    have same := orderedPair_unique core.extensional shape (core.finiteBasis.pair_spec (core.inj x) (core.inj y))
    change core.membership (core.finiteBasis.pair (core.inj x) (core.inj y)) (core.inj graph)
    exact same ▸ member
  · intro member
    exact ⟨core.inj (s.pair x y), member, core.finiteBasis.pair_spec (core.inj x) (core.inj y)⟩

end CoreLaws

namespace CantorianLaws
variable {A : Type u} {s : Signature A} (core : CoreLaws s) (cs : CantorianLaws s)
include cs

theorem singletonImage_spec (x : A) :
    SingletonImage core.membership (core.inj x) (core.inj (s.singletonImage x)) := by
  intro p
  obtain ⟨a, rfl⟩ := core.representative p
  constructor
  · intro member
    refine ⟨core.inj (s.extract a), cs.u1b x a member, ?_⟩
    have same := core.inj_eq.mpr (cs.u1a x a member)
    rw [same]
    exact core.finiteBasis.singleton_spec _
  · rintro ⟨q, member, single⟩
    obtain ⟨b, rfl⟩ := core.representative q
    have same := pair_unique core.extensional single (core.finiteBasis.singleton_spec (core.inj b))
    exact (core.member_congr (core.symmetric (core.inj_eq.mp same)) (core.e1 _)).mp (cs.u2 x b member)

theorem flags_of_bijection (f x : A)
    (bijection : Bijection core.membership (core.inj x) (core.inj (s.singletonImage x)) (core.inj f)) :
    s.flags f x := by
  classical
  have total : ∀ a, s.member a x → ∃ b, s.member b x ∧ s.member (s.pair a (s.singleton b)) f := by
    intro a member
    obtain ⟨y, value, _⟩ := bijection.functionOn.1 (core.inj a) member
    obtain ⟨b, within, single⟩ := (cs.singletonImage_spec core x y).mp (bijection.into _ _ value)
    obtain ⟨b, rfl⟩ := core.representative b
    have same := pair_unique core.extensional single (core.finiteBasis.singleton_spec (core.inj b))
    refine ⟨b, within, (core.at_inj _ _ _).mp ?_⟩
    rw [same] at value
    exact value
  have onto : ∀ y, s.member y (s.singletonImage x) →
      ∃ a, s.member a x ∧ s.member (s.pair a y) f := by
    intro y member
    obtain ⟨a, within, value⟩ := bijection.onto (core.inj y) member
    obtain ⟨a, rfl⟩ := core.representative a
    exact ⟨a, within, (core.at_inj _ _ _).mp value⟩
  have first : s.flag 0 f x := by
    apply Classical.byContradiction
    intro denied
    obtain ⟨b, within, edge⟩ := total _ (cs.k1a f x denied)
    exact cs.k1b f x b ⟨denied, within⟩ edge
  have second : s.flag 1 f x := by
    apply Classical.byContradiction
    intro denied
    obtain ⟨a, within, edge⟩ := onto _ (cs.k2a f x denied)
    exact cs.k2b f x a ⟨denied, within⟩ edge
  have third : s.flag 2 f x := by
    apply Classical.byContradiction
    intro denied
    have edge1 := (core.at_inj _ _ _).mpr (cs.k3p f x denied)
    have edge2 := (core.at_inj _ _ _).mpr (cs.k3q f x denied)
    by_cases same : s.equal (s.argument1 f x) (s.argument2 f x)
    · have quotientSame := core.inj_eq.mpr same
      have imageSame := bijection.toInjection.value_unique (quotientSame ▸ edge1) edge2
      exact cs.k3n f x ⟨denied, same⟩ (core.inj_eq.mp imageSame)
    · have imageSame := core.inj_eq.mpr (cs.k3o f x ⟨denied, same⟩)
      have quotientSame := bijection.unique _ _ _ (imageSame ▸ edge1) edge2
      exact same (core.inj_eq.mp quotientSame)
  exact ⟨first, second, third⟩

theorem singletonGraph_of_flags (f x : A) (flags : s.flags f x) :
    SingletonGraph core.membership (core.inj x) (core.inj (s.graph x (s.singletonImage x))) := by
  intro p
  obtain ⟨a, rfl⟩ := core.representative p
  constructor
  · intro member
    have same := core.inj_eq.mpr (cs.c3 f x a ⟨flags, member⟩)
    refine ⟨core.inj (s.first a), cs.c2 f x a ⟨flags, member⟩,
      core.inj (s.singleton (s.first a)), core.finiteBasis.singleton_spec _, ?_⟩
    rw [same]
    exact core.finiteBasis.pair_spec _ _
  · rintro ⟨b, within, y, single, pair⟩
    obtain ⟨b, rfl⟩ := core.representative b
    have sameSingle := pair_unique core.extensional single (core.finiteBasis.singleton_spec (core.inj b))
    subst y
    have samePair := orderedPair_unique core.extensional pair
      (core.finiteBasis.pair_spec (core.inj b) (core.inj (s.singleton b)))
    have member := cs.c1 f x b ⟨flags, within⟩
    exact (core.member_congr (core.symmetric (core.inj_eq.mp samePair)) (core.e1 _)).mp member

/-- All Cantorian sets of the quotient are strongly Cantorian. The theorem
constructs the graph supplied by the concrete clauses and has no NF
comprehension premise. -/
theorem cantorianAxiom : Axiom core.membership := by
  intro x cantorian
  obtain ⟨x, rfl⟩ := core.representative x
  obtain ⟨image, imageSpec, f, bijection⟩ := cantorian
  have sameImage := imageSpec.unique core.extensional (cs.singletonImage_spec core x)
  subst image
  obtain ⟨f, rfl⟩ := core.representative f
  exact ⟨core.inj (s.graph x (s.singletonImage x)),
    cs.singletonGraph_of_flags core f x (cs.flags_of_bijection core f x bijection)⟩

end CantorianLaws
end OpenTuring.Theory.NF.FiniteAxioms
