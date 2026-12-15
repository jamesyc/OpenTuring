module

public import Std

/-! The three-tag cardinal descent argument, independently of a set theory.
Induction is restricted by an explicit admissibility predicate. In an internal
set model, clients must construct the least relation and prove definability of
the two induction properties used here; unrestricted external induction is
not assumed. Cardinal comparisons refer to the client's represented maps.
-/

@[expose] public section
namespace OpenTuring.SetTheory.Cardinal.TaggedDescent

inductive Tag where
  | zero | one | two
  deriving DecidableEq, Repr

def Tag.next : Tag → Tag
  | .zero => .one
  | .one => .two
  | .two => .zero

def Tag.previous : Tag → Tag
  | .zero => .two
  | .one => .zero
  | .two => .one

@[simp] theorem Tag.previous_next (tag : Tag) : tag.next.previous = tag := by cases tag <;> rfl
@[simp] theorem Tag.next_previous (tag : Tag) : tag.previous.next = tag := by cases tag <;> rfl

theorem Tag.next_ne (tag : Tag) : tag.next ≠ tag := by cases tag <;> decide
theorem Tag.next_next_ne (tag : Tag) : tag.next.next ≠ tag := by cases tag <;> decide

/-- Cardinal operations needed by the descent. These are mathematical
operations and their laws, with no finiteness or Infinity assumption. -/
structure Operations (V : Type u) where
  below : V → V → Prop
  same : V → V → Prop
  singleton : V → V
  power : V → V
  universalSet : V
  same_refl : ∀ a, same a a
  same_symm : ∀ {a b}, same a b → same b a
  same_trans : ∀ {a b c}, same a b → same b c → same a c
  same_below : ∀ {a b}, same a b → below a b
  below_trans : ∀ {a b c}, below a b → below b c → below a c
  singleton_same : ∀ {a b}, same a b → same (singleton a) (singleton b)
  singleton_reflect_same : ∀ {a b}, same (singleton a) (singleton b) → same a b
  singleton_reflect_below : ∀ {a b}, below (singleton a) (singleton b) → below a b
  singleton_bound : ∀ a, below (singleton a) (singleton universalSet)
  power_same : ∀ {a b}, same a b → same (power a) (power b)
  power_below : ∀ {a b}, below a b → below (power a) (power b)
  exchange : ∀ a, same (singleton (power a)) (power (singleton a))
  power_universalSet : power universalSet = universalSet
  diagonal : ∀ a, ¬below (power a) (singleton a)
  singleton_preimage : ∀ {a}, below a (singleton universalSet) → ∃ y, same a (singleton y)

namespace Operations
variable {V : Type u} (o : Operations V)

abbrev bound := o.singleton o.universalSet

theorem universalSet_not_below : ¬o.below o.universalSet o.bound := by
  simpa only [o.power_universalSet] using o.diagonal o.universalSet

theorem power_bound_same : o.same o.bound (o.power o.bound) := by
  simpa only [o.power_universalSet] using o.exchange o.universalSet

theorem below_bound_of_same_singleton {a y : V} (h : o.same a (o.singleton y)) :
    o.below a o.bound := o.below_trans (o.same_below h) (o.singleton_bound y)

theorem same_power_of_common {a y z : V}
    (hy : o.same a (o.singleton y)) (hz : o.same a (o.singleton z)) :
    o.same (o.power y) (o.power z) :=
  o.power_same (o.singleton_reflect_same (o.same_trans (o.same_symm hy) hz))

end Operations

/-- A least relation with cyclic tags. `admissible` restricts its induction
principle; a membership-model client can use stratified definability here. -/
structure Relation {V : Type u} (o : Operations V)
    (admissible : (V → Tag → Prop) → Prop) where
  holds : V → Tag → Prop
  first : ∀ {a}, ¬o.below a o.bound → holds a .one
  next : ∀ {a y tag}, o.same a (o.singleton y) → holds (o.power y) tag → holds a tag.next
  inverse : ∀ {a tag}, holds a tag →
    (¬o.below a o.bound ∧ tag = .one) ∨
      ∃ y previous, o.same a (o.singleton y) ∧ holds (o.power y) previous ∧ tag = previous.next
  induction : ∀ (P : V → Tag → Prop), admissible P →
    (∀ a, ¬o.below a o.bound → P a .one) →
    (∀ a y tag, o.same a (o.singleton y) → holds (o.power y) tag →
      P (o.power y) tag → P a tag.next) →
    ∀ a tag, holds a tag → P a tag

namespace Relation
variable {V : Type u} {o : Operations V} {admissible : (V → Tag → Prop) → Prop}
variable (r : Relation o admissible)

theorem transfer {a b : V} {tag : Tag} (same : o.same a b) (tagged : r.holds a tag) :
    r.holds b tag := by
  rcases r.inverse tagged with ⟨outside, rfl⟩ | ⟨y, previous, hy, previousTagged, rfl⟩
  · exact r.first (fun hb => outside (o.below_trans (o.same_below same) hb))
  · exact r.next (o.same_trans (o.same_symm same) hy) previousTagged

def UniqueProperty (a : V) (tag : Tag) : Prop := ∀ other, r.holds a other → other = tag

theorem unique (defined : admissible r.UniqueProperty) {a : V} {tag other : Tag}
    (first : r.holds a tag) (second : r.holds a other) : other = tag := by
  have all : ∀ a tag, r.holds a tag → r.UniqueProperty a tag := by
    apply r.induction _ defined
    · intro a outside other second
      rcases r.inverse second with ⟨_, same⟩ | ⟨y, previous, hy, _, _⟩
      · exact same
      · exact False.elim (outside (o.below_bound_of_same_singleton hy))
    · intro a y tag hy _ ih other second
      rcases r.inverse second with ⟨outside, _⟩ | ⟨z, previous, hz, tagged, same⟩
      · exact False.elim (outside (o.below_bound_of_same_singleton hy))
      · have common := o.same_power_of_common hy hz
        have moved := r.transfer (o.same_symm common) tagged
        have equal := ih previous moved
        rw [same, equal]
  exact all a tag first other second

def ShiftProperty (a : V) (tag : Tag) : Prop :=
  r.holds (o.singleton a) tag.next ∨ r.holds (o.singleton a) tag.next.next

theorem shift (defined : admissible r.ShiftProperty)
    (comparison : ∀ a, ¬o.below a o.bound → o.below o.bound a)
    {a : V} {tag : Tag} (tagged : r.holds a tag) : r.ShiftProperty a tag := by
  classical
  apply r.induction _ defined ?_ ?_ a tag tagged
  · intro a outside
    have lower := comparison a outside
    by_cases powerOutside : o.below (o.power a) o.bound
    · obtain ⟨y, equal⟩ := o.singleton_preimage powerOutside
      have boundPower : o.below o.bound (o.power a) :=
        o.below_trans (o.same_below o.power_bound_same) (o.power_below lower)
      have lifted : o.below (o.singleton o.universalSet) (o.singleton y) :=
        o.below_trans boundPower (o.same_below equal)
      have whole : o.below o.universalSet y := o.singleton_reflect_below lifted
      have wholePower : o.below o.universalSet (o.power y) := by
        simpa only [o.power_universalSet] using o.power_below whole
      have outsideY : ¬o.below (o.power y) o.bound :=
        fun h => o.universalSet_not_below (o.below_trans wholePower h)
      have first := r.first outsideY
      have second := r.next equal first
      exact Or.inr (r.next (o.same_refl (o.singleton a)) second)
    · exact Or.inl (r.next (o.same_refl (o.singleton a)) (r.first powerOutside))
  · intro a y tag equal _ ih
    have nextEqual := o.singleton_same equal
    rcases ih with left | right
    · exact Or.inl (r.next nextEqual (r.transfer (o.exchange y) left))
    · exact Or.inr (r.next nextEqual (r.transfer (o.exchange y) right))

theorem not_fixed (uniqueDefined : admissible r.UniqueProperty)
    (shiftDefined : admissible r.ShiftProperty)
    (comparison : ∀ a, ¬o.below a o.bound → o.below o.bound a)
    {a : V} {tag : Tag} (tagged : r.holds a tag) : ¬o.same a (o.singleton a) := by
  intro fixed
  have shifted := r.shift shiftDefined comparison tagged
  rcases shifted with one | two
  · exact tag.next_ne (r.unique uniqueDefined tagged (r.transfer (o.same_symm fixed) one))
  · exact tag.next_next_ne (r.unique uniqueDefined tagged (r.transfer (o.same_symm fixed) two))

def Untagged (a : V) : Prop := ¬∃ tag, r.holds a tag

/-- A nonempty collection of untagged objects cannot have a greatest member.
This is the point where finite-set maximality will contradict the descent. -/
theorem no_untagged_maximum (a : V) (untagged : r.Untagged a)
    (maximum : ∀ b, r.Untagged b → o.below b a) : False := by
  classical
  have bound : o.below a o.bound := by
    by_cases h : o.below a o.bound
    · exact h
    · exact False.elim (untagged ⟨.one, r.first h⟩)
  obtain ⟨y, equal⟩ := o.singleton_preimage bound
  have untaggedPower : r.Untagged (o.power y) := by
    rintro ⟨tag, tagged⟩
    exact untagged ⟨tag.next, r.next equal tagged⟩
  exact o.diagonal y (o.below_trans (maximum (o.power y) untaggedPower) (o.same_below equal))

/-- The complete cardinal contradiction. A client supplies finite maximality
for the represented untagged collection and the two checked induction types. -/
theorem contradiction (uniqueDefined : admissible r.UniqueProperty)
    (shiftDefined : admissible r.ShiftProperty)
    (comparison : ∀ a, ¬o.below a o.bound → o.below o.bound a)
    (empty : V) (fixed : o.same empty (o.singleton empty))
    (maximality : r.Untagged empty → ∃ a, r.Untagged a ∧
      ∀ b, r.Untagged b → o.below b a) : False := by
  classical
  by_cases tagged : ∃ tag, r.holds empty tag
  · obtain ⟨tag, tagged⟩ := tagged
    exact r.not_fixed uniqueDefined shiftDefined comparison tagged fixed
  · obtain ⟨a, untagged, maximum⟩ := maximality tagged
    exact r.no_untagged_maximum a untagged maximum

end Relation
end OpenTuring.SetTheory.Cardinal.TaggedDescent
