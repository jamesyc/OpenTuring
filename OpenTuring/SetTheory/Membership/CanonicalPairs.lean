module
public import OpenTuring.SetTheory.Membership.Context

/-! Selected singleton and Kuratowski pair operations from pairing alone.
Extensionality is used only to identify any other witnesses with the selected
ones; the construction is independent of a particular set theory. -/
@[expose] public section
namespace OpenTuring.SetTheory.Membership.Pairing
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.Logic.FirstOrder.Internal

variable {V : Type u} {E : V → V → Prop} (pairs : Pairing E)

noncomputable def singleton (x : V) : V := pairs.pair x x

theorem mem_singleton (x y : V) : E y (pairs.singleton x) ↔ y = x := by
  simp only [singleton,pairs.mem_pair,or_self]

theorem singleton_spec (x : V) : Pair E x x (pairs.singleton x) := pairs.mem_pair x x

noncomputable def orderedPair (x y : V) : V := pairs.pair (pairs.singleton x) (pairs.pair x y)

theorem orderedPair_spec (x y : V) : OrderedPair E x y (pairs.orderedPair x y) :=
  ⟨pairs.singleton x,pairs.pair x y,pairs.singleton_spec x,pairs.mem_pair x y,
    pairs.mem_pair _ _⟩

theorem pair_iff_eq (extensional : Extensional E) (x y p : V) :
    Pair E x y p ↔ p = pairs.pair x y :=
  ⟨fun h => pair_unique extensional h (pairs.mem_pair x y),
    fun h => h ▸ pairs.mem_pair x y⟩

theorem singleton_iff_eq (extensional : Extensional E) (x p : V) :
    Pair E x x p ↔ p = pairs.singleton x := pairs.pair_iff_eq extensional x x p

theorem orderedPair_iff_eq (extensional : Extensional E) (x y p : V) :
    OrderedPair E x y p ↔ p = pairs.orderedPair x y :=
  ⟨fun h => orderedPair_unique extensional h (pairs.orderedPair_spec x y),
    fun h => h ▸ pairs.orderedPair_spec x y⟩

@[simp] theorem singleton_eq_iff (x y : V) : pairs.singleton x = pairs.singleton y ↔ x = y := by
  constructor
  · intro h
    have hx := (pairs.mem_singleton x x).mpr rfl
    rw [h] at hx
    exact (pairs.mem_singleton y x).mp hx
  · exact congrArg pairs.singleton

@[simp] theorem orderedPair_eq_iff (x y a b : V) :
    pairs.orderedPair x y = pairs.orderedPair a b ↔ x = a ∧ y = b := by
  constructor
  · intro h
    have hp := pairs.orderedPair_spec x y
    rw [h] at hp
    exact orderedPair_injective hp (pairs.orderedPair_spec a b)
  · rintro ⟨rfl,rfl⟩
    rfl

end OpenTuring.SetTheory.Membership.Pairing
