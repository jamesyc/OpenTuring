module
public import Foundation.FirstOrder.SetTheory.Ordinal
public import OpenTuring.SetTheory.GateModel.WellFounded

/-! A transitive container closed under powersets and a definable collection
schema supply the operations used to construct the well-founded ZF model. -/
@[expose] public section
namespace OpenTuring.GateModel
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V]

structure CollectionModel (V : Type) [SetStructure V] : Prop where
  extensionality : ∀ x y : V, (∀ z : V, z ∈ x ↔ z ∈ y) → x = y
  container : ∀ a : V, ∃ d : V, a ∈ d ∧ ∀ x ∈ d,
    (∃ w ∈ d, ∀ y : V, y ⊆ x → y ∈ w) ∧ x ⊆ d
  collection : ∀ R : V → V → Prop, (ℒₛₑₜ-relation R) → ∀ A : V,
    ∃ B : V, (∀ x ∈ A, (∃ y, R x y) → ∃ z ∈ B, R x z) ∧
      (∀ y ∈ B, ∃ x, R x y)

namespace CollectionModel

variable (model : CollectionModel V)
include model

theorem separate (A : V) (P : V → Prop) (defP : ℒₛₑₜ-predicate P) :
    ∃ B : V, ∀ y : V, y ∈ B ↔ y ∈ A ∧ P y := by
  let R (x y : V) := x = y ∧ x ∈ A ∧ P x
  have defR : ℒₛₑₜ-relation R := by unfold R; definability
  obtain ⟨B, collects, witnesses⟩ := model.collection R defR A
  refine ⟨B, fun y => ?_⟩
  constructor
  · intro present
    obtain ⟨x, eq, belongs, holds⟩ := witnesses y present
    exact eq ▸ ⟨belongs, holds⟩
  · rintro ⟨inside, holds⟩
    obtain ⟨z, has, eq, _⟩ := collects y inside ⟨y, rfl, inside, holds⟩
    exact eq.symm ▸ has

theorem empty [Nonempty V] : ∃ e : V, ∀ y : V, y ∉ e := by
  let a : V := Classical.arbitrary V
  obtain ⟨e, _, proves⟩ := model.collection (fun _ _ => False) (by definability) a
  exact ⟨e, fun y hy => (proves y hy).choose_spec⟩

theorem pair [Nonempty V] (a b : V) :
    ∃ d : V, ∀ x : V, x ∈ d ↔ x = a ∨ x = b := by
  obtain ⟨e, empty⟩ := model.empty
  obtain ⟨c, eIn, bounds⟩ := model.container e
  obtain ⟨w, wIn, power⟩ := (bounds e eIn).1
  have eInW := power e (fun _ h => h)
  have distinct : e ≠ w := fun eq => empty e (eq.symm ▸ eInW)
  let R (x y : V) := (x = e ∧ y = a) ∨ (x = w ∧ y = b)
  have defR : ℒₛₑₜ-relation R := by unfold R; definability
  obtain ⟨d, collects, witnesses⟩ := model.collection R defR c
  refine ⟨d, fun x => ?_⟩
  constructor
  · intro present
    obtain ⟨_, left | right⟩ := witnesses x present
    · exact .inl left.2
    · exact .inr right.2
  · rintro (same | same)
    · subst x
      obtain ⟨y, shows, left | right⟩ := collects e eIn ⟨a, .inl ⟨rfl,rfl⟩⟩
      · exact left.2 ▸ shows
      · exact (distinct right.1).elim
    · subst x
      obtain ⟨y, shows, left | right⟩ := collects w wIn ⟨b, .inr ⟨rfl,rfl⟩⟩
      · exact (distinct left.1.symm).elim
      · exact right.2 ▸ shows

theorem union (a : V) : ∃ b : V, ∀ x : V, x ∈ b ↔ ∃ y ∈ a, x ∈ y := by
  obtain ⟨c, ac, bounds⟩ := model.container a
  obtain ⟨b,hb⟩ := model.separate c (fun x => ∃ y ∈ a, x ∈ y) (by definability)
  refine ⟨b, fun x => (hb x).trans (and_iff_right_of_imp fun ⟨y, ya, xy⟩ =>
    (bounds y ((bounds a ac).2 y ya)).2 x xy)⟩

theorem power (a : V) : ∃ b : V, ∀ x : V, x ∈ b ↔ x ⊆ a := by
  obtain ⟨c, ac, bounds⟩ := model.container a
  obtain ⟨w, _, power⟩ := (bounds a ac).1
  obtain ⟨b,hb⟩ := model.separate w (fun x => x ⊆ a) (by definability)
  exact ⟨b, fun x => (hb x).trans (and_iff_right_of_imp (power x))⟩

theorem inductiveSet [Nonempty V] : ∃ I : V,
    (∀ e : V, (∀ y : V, y ∉ e) → e ∈ I) ∧
    ∀ x ∈ I, ∀ y : V, (∀ z : V, z ∈ y ↔ z = x ∨ z ∈ x) → y ∈ I := by
  obtain ⟨e, empty⟩ := model.empty
  obtain ⟨d, hasEmpty, bounds⟩ := model.container e
  let ordinalPart (x : V) := IsTransitive x ∧ ∀ y ∈ x, IsTransitive y
  have defPart : ℒₛₑₜ-predicate ordinalPart := by unfold ordinalPart; definability
  obtain ⟨I, has⟩ := model.separate d ordinalPart defPart
  refine ⟨I, ?_, ?_⟩
  · intro u noMembers
    have same : u = e := model.extensionality u e fun y =>
      ⟨fun found => (noMembers y found).elim, fun found => (empty y found).elim⟩
    subst u
    exact (has e).mpr ⟨hasEmpty, ⟨⟨fun x hx => (empty x hx).elim⟩, fun x hx => (empty x hx).elim⟩⟩
  · intro x xI y next
    obtain ⟨xD, trans, transMembers⟩ := (has x).mp xI
    obtain ⟨w, wD, pow⟩ := (bounds x xD).1
    have ySub : y ⊆ w := by
      intro z zy
      rcases (next z).mp zy with same | inside
      · subst z
        exact pow x (fun _ h => h)
      · exact pow z (trans.transitive z inside)
    obtain ⟨u, uD, sup⟩ := (bounds w wD).1
    have yD := (bounds u uD).2 y (sup y ySub)
    have sub : x ⊆ y := fun z h => (next z).mpr (.inr h)
    refine (has y).mpr ⟨yD, ⟨?_, ?_⟩⟩
    · refine ⟨fun z zy t tz => ?_⟩
      rcases (next z).mp zy with rfl | prev
      · exact sub t tz
      · exact sub t (trans.transitive z prev t tz)
    · intro z zy
      rcases (next z).mp zy with rfl | prev
      · exact trans
      · exact transMembers z prev

theorem replace (A : V) (R : V → V → Prop) (defR : ℒₛₑₜ-relation R)
    (unique : ∀ x y z, R x y → R x z → y = z) : ∃ B : V, ∀ y, y ∈ B ↔ ∃ x ∈ A, R x y := by
  let restricted (x y : V) := x ∈ A ∧ R x y
  have restriction : ℒₛₑₜ-relation restricted := by unfold restricted; definability
  obtain ⟨B, collects, witnesses⟩ := model.collection restricted restriction A
  refine ⟨B, fun y => ⟨witnesses y, ?_⟩⟩
  rintro ⟨x, xA, atY⟩
  obtain ⟨z, zB, _, atZ⟩ := collects x xA ⟨y, xA, atY⟩
  have eq := unique x _ _ atZ atY
  exact eq ▸ zB


/-- Turn the collection presentation into the ordinary operations of ZF minus Foundation. -/
theorem zfMinus [Nonempty V] : ZFWithoutFoundationWithTransitiveSupersets V where
  ext := model.extensionality
  empty := model.empty
  pair := model.pair
  union := model.union
  power := model.power
  sep P h x := model.separate x P h
  repl F h unique x := model.replace x F h unique
  trans x := by
    obtain ⟨d,xd,closed⟩ := model.container x
    exact ⟨d,xd,fun y hy => (closed y hy).2⟩
  infinity := by
    obtain ⟨I,emptyIn,closed⟩ := model.inductiveSet
    obtain ⟨e,empty⟩ := model.empty
    refine ⟨I, ⟨e,emptyIn e empty,empty⟩, fun x hx => ?_⟩
    obtain ⟨s,hs⟩ := model.pair x x
    obtain ⟨p,hp⟩ := model.pair x s
    obtain ⟨u,hu⟩ := model.union p
    have spec (z : V) : z ∈ u ↔ z = x ∨ z ∈ x := by
      simp [hu, hp, hs, or_comm]
    exact ⟨u,closed x hx u spec,spec⟩

end CollectionModel
end OpenTuring.GateModel
