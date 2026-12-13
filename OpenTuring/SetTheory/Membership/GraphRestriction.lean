module
public import OpenTuring.SetTheory.Membership.Context

/-! Restriction laws for arbitrary membership-coded graphs. Existence belongs
with the caller's Separation capability; the laws themselves need none. -/
@[expose] public section
namespace OpenTuring.SetTheory.Membership
open OpenTuring.Logic.FirstOrder OpenTuring.SetTheory.Arithmetic
variable {V : Type u} {E : V → V → Prop}

def Restricts (E : V → V → Prop) (original domain result : V) : Prop :=
  ∀ p, E p result ↔ E p original ∧ ∃ x, E x domain ∧ ∃ y, OrderedPair E x y p

namespace Restricts

theorem unique (extensional : Internal.Extensional E) {original domain a b : V}
    (ha : Restricts E original domain a) (hb : Restricts E original domain b) : a = b :=
  extensional a b fun p => (ha p).trans (hb p).symm

theorem value {f domain g x y : V} (restriction : Restricts E f domain g) :
    At E g x y ↔ E x domain ∧ At E f x y := by
  constructor
  · rintro ⟨p, hp, hxy⟩
    obtain ⟨original, a, ha, b, pair⟩ := (restriction p).mp hp
    obtain ⟨rfl, rfl⟩ := Internal.orderedPair_injective hxy pair
    exact ⟨ha, p, original, hxy⟩
  · rintro ⟨hx, p, hp, hxy⟩
    exact ⟨p, (restriction p).mpr ⟨hp, x, hx, y, hxy⟩, hxy⟩

theorem function {f domain cut g : V} (hf : FunctionOn E f domain)
    (sub : Subset E cut domain) (restriction : Restricts E f cut g) : FunctionOn E g cut := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, unique⟩ := hf.1 x (sub x hx)
    exact ⟨y, restriction.value.mpr ⟨hx, hy⟩, fun z hz => unique z (restriction.value.mp hz).2⟩
  · intro p hp
    obtain ⟨_, x, hx, y, pair⟩ := (restriction p).mp hp
    exact ⟨x, y, hx, pair⟩

theorem nested {f a b g h : V} (sub : Subset E b a)
    (first : Restricts E f a g) (second : Restricts E g b h) : Restricts E f b h := by
  intro p
  rw [second, first]
  constructor
  · rintro ⟨⟨orig, _⟩, parts⟩
    exact ⟨orig, parts⟩
  · rintro ⟨orig, x, hx, y, pxy⟩
    exact ⟨⟨orig, x, sub x hx, y, pxy⟩, x, hx, y, pxy⟩

theorem identical (extensional : Internal.Extensional E) {f g dom : V}
    (hf : FunctionOn E f dom) (restriction : Restricts E f dom g) : f = g := by
  apply extensional
  intro p
  refine ⟨fun h => (restriction p).mpr ?_, fun h => ((restriction p).mp h).1⟩
  obtain ⟨x, y, hx, pair⟩ := hf.2 p h
  exact ⟨h, x, hx, y, pair⟩

end Restricts
end OpenTuring.SetTheory.Membership
