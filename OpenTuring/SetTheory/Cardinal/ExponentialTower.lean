module

public import Std

/-! The five-residue exponential tower argument.

Comparisons are represented injections, not external cardinalities. Tower
induction is restricted by an explicit admissibility predicate, so a set-model
client must supply the stratified definitions of the four predicates used
below. No induction over an externally infinite sequence is assumed.
-/

@[expose] public section
namespace OpenTuring.SetTheory.Cardinal.ExponentialTower

inductive Tag where
  | zero | one | two | three | four
  deriving DecidableEq, Repr

def Tag.next : Tag → Tag
  | .zero => .one
  | .one => .two
  | .two => .three
  | .three => .four
  | .four => .zero

def Tag.previous : Tag → Tag
  | .zero => .four
  | .one => .zero
  | .two => .one
  | .three => .two
  | .four => .three

@[simp] theorem Tag.previous_next (tag : Tag) : tag.next.previous = tag := by cases tag <;> rfl
@[simp] theorem Tag.next_previous (tag : Tag) : tag.previous.next = tag := by cases tag <;> rfl

theorem Tag.next_ne (tag : Tag) : tag.next ≠ tag := by cases tag <;> decide
theorem Tag.next_two_ne (tag : Tag) : tag.next.next ≠ tag := by cases tag <;> decide
theorem Tag.next_three_ne (tag : Tag) : tag.next.next.next ≠ tag := by cases tag <;> decide
theorem Tag.next_four_ne (tag : Tag) : tag.next.next.next.next ≠ tag := by cases tag <;> decide

/-- Singleton and power-set operations at their actual type levels. -/
structure Operations (V : Type u) where
  below : V → V → Prop
  singleton : V → V
  power : V → V
  below_refl : ∀ a, below a a
  below_trans : ∀ {a b c}, below a b → below b c → below a c
  singleton_below : ∀ {a b}, below a b → below (singleton a) (singleton b)
  singleton_reflect : ∀ {a b}, below (singleton a) (singleton b) → below a b
  power_below : ∀ {a b}, below a b → below (power a) (power b)
  exchange_forward : ∀ a, below (singleton (power a)) (power (singleton a))
  exchange_backward : ∀ a, below (power (singleton a)) (singleton (power a))
  diagonal : ∀ a, ¬below (power a) (singleton a)
  singleton_preimage : ∀ {a z}, below a (singleton z) →
    ∃ y, below a (singleton y) ∧ below (singleton y) a

namespace Operations
variable {V : Type u} (o : Operations V)

def Same (a b : V) : Prop := o.below a b ∧ o.below b a

theorem same_refl (a : V) : o.Same a a := ⟨o.below_refl a, o.below_refl a⟩
theorem same_symm {a b : V} (h : o.Same a b) : o.Same b a := ⟨h.2, h.1⟩
theorem same_trans {a b c : V} (ab : o.Same a b) (bc : o.Same b c) : o.Same a c :=
  ⟨o.below_trans ab.1 bc.1, o.below_trans bc.2 ab.2⟩
theorem singleton_same {a b : V} (h : o.Same a b) :
    o.Same (o.singleton a) (o.singleton b) :=
  ⟨o.singleton_below h.1, o.singleton_below h.2⟩
theorem power_same {a b : V} (h : o.Same a b) : o.Same (o.power a) (o.power b) :=
  ⟨o.power_below h.1, o.power_below h.2⟩
theorem exchange (a : V) : o.Same (o.singleton (o.power a)) (o.power (o.singleton a)) :=
  ⟨o.exchange_forward a, o.exchange_backward a⟩

/-- Typed exponentiation: the witness is one level below both endpoints. -/
def Exp (base result : V) : Prop :=
  ∃ y, o.Same base (o.singleton y) ∧ o.Same result (o.power y)

theorem exp_self (a : V) : o.Exp (o.singleton a) (o.power a) :=
  ⟨a, o.same_refl _, o.same_refl _⟩

theorem exp_mono {a b a' b' : V} (first : o.Exp a b) (second : o.Exp a' b')
    (lower : o.below a a') : o.below b b' := by
  obtain ⟨y, ay, byValue⟩ := first
  obtain ⟨z, az, bz⟩ := second
  have yz : o.below y z := o.singleton_reflect (o.below_trans ay.2 (o.below_trans lower az.1))
  exact o.below_trans byValue.1 (o.below_trans (o.power_below yz) bz.2)

theorem exp_shift {a b : V} (h : o.Exp a b) : o.Exp (o.singleton a) (o.singleton b) := by
  obtain ⟨y, ay, byValue⟩ := h
  exact ⟨o.singleton y, o.singleton_same ay,
    o.same_trans (o.singleton_same byValue) (o.exchange y)⟩

theorem exp_exists {a z : V} (bound : o.below a (o.singleton z)) : ∃ b, o.Exp a b := by
  obtain ⟨y, lower, upper⟩ := o.singleton_preimage bound
  exact ⟨o.power y, y, ⟨lower, upper⟩, o.same_refl _⟩

theorem exp_strict {a b : V} (h : o.Exp a b) : ¬o.below b a := by
  obtain ⟨y, ay, byValue⟩ := h
  intro lower
  exact o.diagonal y (o.below_trans byValue.2 (o.below_trans lower ay.1))

def singletonIterate : Nat → V → V
  | 0, a => a
  | n + 1, a => o.singleton (singletonIterate n a)

def powerIterate : Nat → V → V
  | 0, a => a
  | n + 1, a => o.power (powerIterate n a)

theorem singletonIterate_below (n : Nat) {a b : V} (h : o.below a b) :
    o.below (o.singletonIterate n a) (o.singletonIterate n b) := by
  induction n with
  | zero => exact h
  | succ n ih => exact o.singleton_below ih

theorem powerIterate_below (n : Nat) {a b : V} (h : o.below a b) :
    o.below (o.powerIterate n a) (o.powerIterate n b) := by
  induction n with
  | zero => exact h
  | succ n ih => exact o.power_below ih

theorem exchange_iterate (n : Nat) (a : V) :
    o.Same (o.singletonIterate n (o.power a)) (o.power (o.singletonIterate n a)) := by
  induction n with
  | zero => exact o.same_refl _
  | succ n ih => exact o.same_trans (o.singleton_same ih) (o.exchange _)

theorem exchange_iterates (n m : Nat) (a : V) :
    o.Same (o.singletonIterate n (o.powerIterate m a))
      (o.powerIterate m (o.singletonIterate n a)) := by
  induction m with
  | zero => exact o.same_refl _
  | succ m ih => exact o.same_trans (o.exchange_iterate n _) (o.power_same ih)

end Operations

/-- Elementary size facts for the two-element base of the tower. -/
structure Base {V : Type u} (o : Operations V) where
  Two : V → Prop
  GeTwo : V → Prop
  two_geTwo : ∀ {a}, Two a → GeTwo a
  two_below : ∀ {a b}, Two a → GeTwo b → o.below a b
  singleton_two : ∀ {a}, Two a → Two (o.singleton a)
  two_exp : ∀ {a}, Two a → ∃ b, o.Exp a b
  exp_geTwo : ∀ {a b}, GeTwo a → o.Exp a b → GeTwo b
  exp_not_below_two : ∀ {a b c}, GeTwo a → o.Exp a b → Two c → ¬o.below b c

/-- The least five families, with only the client's admissible induction
instances. Set models construct this relation using comprehension. -/
structure Relation {V : Type u} (o : Operations V) (base : Base o)
    (admissible : (V → Tag → Prop) → Prop) where
  holds : V → Tag → Prop
  first : ∀ {a}, base.Two a → holds a .zero
  next : ∀ {a b tag}, holds a tag → o.Exp a b → holds b tag.next
  inverse : ∀ {a tag}, holds a tag →
    (tag = .zero ∧ base.Two a) ∨ ∃ b, holds b tag.previous ∧ o.Exp b a
  induction : ∀ (P : V → Tag → Prop), admissible P →
    (∀ a, base.Two a → P a .zero) →
    (∀ a b tag, holds a tag → P a tag → o.Exp a b → P b tag.next) →
    ∀ a tag, holds a tag → P a tag

namespace Relation
variable {V : Type u} {o : Operations V} {base : Base o}
variable {admissible : (V → Tag → Prop) → Prop} (r : Relation o base admissible)

def GeTwoProperty (_r : Relation o base admissible) (a : V) (_ : Tag) : Prop := base.GeTwo a
def ShiftProperty (a : V) (tag : Tag) : Prop := r.holds (o.singleton a) tag
def NoGapProperty (a : V) (_ : Tag) : Prop :=
  ∀ b other, r.holds b other → o.below b a ∨ ∃ e, o.Exp a e ∧ o.below e b
def UniqueProperty (a : V) (tag : Tag) : Prop :=
  ∀ b other, r.holds b other → o.Same a b → other = tag

theorem geTwo (defined : admissible r.GeTwoProperty) {a : V} {tag : Tag}
    (tagged : r.holds a tag) : base.GeTwo a := by
  apply r.induction _ defined ?_ ?_ a tag tagged
  · exact fun _ h => base.two_geTwo h
  · exact fun _ _ _ _ h step => base.exp_geTwo h step

theorem shift (defined : admissible r.ShiftProperty) {a : V} {tag : Tag}
    (tagged : r.holds a tag) : r.holds (o.singleton a) tag := by
  apply r.induction _ defined ?_ ?_ a tag tagged
  · exact fun _ h => r.first (base.singleton_two h)
  · exact fun _ _ _ _ ih step => r.next ih (o.exp_shift step)

theorem noGap (geTwoDefined : admissible r.GeTwoProperty)
    (defined : admissible r.NoGapProperty) {a b : V} {tag other : Tag}
    (first : r.holds a tag) (second : r.holds b other) :
    o.below b a ∨ ∃ e, o.Exp a e ∧ o.below e b := by
  have all : ∀ a tag, r.holds a tag → r.NoGapProperty a tag := by
    apply r.induction _ defined
    · intro a two b other tagged
      rcases r.inverse tagged with ⟨_, twoB⟩ | ⟨previous, hp, exponential⟩
      · exact Or.inl (base.two_below twoB (base.two_geTwo two))
      · obtain ⟨e, he⟩ := base.two_exp two
        exact Or.inr ⟨e, he, o.exp_mono he exponential
          (base.two_below two (r.geTwo geTwoDefined hp))⟩
    · intro a a' tag ha ih step b other tagged
      rcases r.inverse tagged with ⟨_, twoB⟩ | ⟨previous, hp, exponential⟩
      · exact Or.inl (base.two_below twoB (base.exp_geTwo (r.geTwo geTwoDefined ha) step))
      · rcases ih previous other.previous hp with lower | ⟨e, he, lower⟩
        · exact Or.inl (o.exp_mono exponential step lower)
        · have upper : o.below a' previous :=
            o.below_trans (o.exp_mono step he (o.below_refl a)) lower
          obtain ⟨y, py, result⟩ := exponential
          obtain ⟨e', he'⟩ := o.exp_exists (o.below_trans upper py.1)
          exact Or.inr ⟨e', he', o.exp_mono he' ⟨y, py, result⟩ upper⟩
  exact all a tag first b other second

theorem unique (geTwoDefined : admissible r.GeTwoProperty)
    (noGapDefined : admissible r.NoGapProperty)
    (defined : admissible r.UniqueProperty) {a b : V} {tag other : Tag}
    (first : r.holds a tag) (second : r.holds b other) (same : o.Same a b) : other = tag := by
  have all : ∀ a tag, r.holds a tag → r.UniqueProperty a tag := by
    apply r.induction _ defined
    · intro a two b other tagged same
      rcases r.inverse tagged with ⟨tagEq, _⟩ | ⟨previous, hp, exponential⟩
      · exact tagEq
      · exact False.elim (base.exp_not_below_two (r.geTwo geTwoDefined hp) exponential two same.2)
    · intro a a' tag ha ih step b other tagged same
      rcases r.inverse tagged with ⟨_, twoB⟩ | ⟨previous, hp, exponential⟩
      · exact False.elim (base.exp_not_below_two (r.geTwo geTwoDefined ha) step twoB same.1)
      · have lower : o.below previous a := by
          rcases r.noGap geTwoDefined noGapDefined ha hp with lower | ⟨e, he, bound⟩
          · exact lower
          · exact False.elim (o.exp_strict exponential
              (o.below_trans same.2 (o.below_trans (o.exp_mono step he (o.below_refl a)) bound)))
        have upper : o.below a previous := by
          rcases r.noGap geTwoDefined noGapDefined hp ha with upper | ⟨e, he, bound⟩
          · exact upper
          · exact False.elim (o.exp_strict step
              (o.below_trans same.1 (o.below_trans (o.exp_mono exponential he (o.below_refl previous)) bound)))
        have tags : other.previous = tag := ih previous other.previous hp ⟨upper, lower⟩
        have result := congrArg Tag.next tags
        simpa only [Tag.next_previous] using result
  exact all a tag first b other second same

theorem power_holds (defined : admissible r.ShiftProperty) {a : V} {tag : Tag}
    (tagged : r.holds a tag) : r.holds (o.power a) tag.next :=
  r.next (r.shift defined tagged) (o.exp_self a)

theorem singletonIterate_holds (defined : admissible r.ShiftProperty) (n : Nat)
    {a : V} {tag : Tag} (tagged : r.holds a tag) : r.holds (o.singletonIterate n a) tag := by
  induction n with
  | zero => exact tagged
  | succ n ih => exact r.shift defined ih

private theorem advance_below (geTwoDefined : admissible r.GeTwoProperty)
    (noGapDefined : admissible r.NoGapProperty) (uniqueDefined : admissible r.UniqueProperty)
    {a a' b : V} {tag other : Tag} (ha : r.holds a tag) (hb : r.holds b other)
    (different : tag ≠ other) (lower : o.below a b) (step : o.Exp a a') : o.below a' b := by
  rcases r.noGap geTwoDefined noGapDefined ha hb with upper | ⟨e, he, bound⟩
  · exact False.elim (different (r.unique geTwoDefined noGapDefined uniqueDefined ha hb ⟨lower, upper⟩).symm)
  · exact o.below_trans (o.exp_mono step he (o.below_refl a)) bound

/-- A three-step exponential window cannot contain a tower size with the
preceding residue. This finite obstruction is independent of the set model. -/
theorem window_contradiction (geTwoDefined : admissible r.GeTwoProperty)
    (noGapDefined : admissible r.NoGapProperty) (uniqueDefined : admissible r.UniqueProperty)
    {a₀ a₁ a₂ a₃ b : V} {tag : Tag} (first : r.holds a₀ tag.next)
    (middle : r.holds b tag) (step₀ : o.Exp a₀ a₁) (step₁ : o.Exp a₁ a₂)
    (step₂ : o.Exp a₂ a₃) (lower : o.below a₀ b) (upper : o.below b a₃) : False := by
  have lower₁ := r.advance_below geTwoDefined noGapDefined uniqueDefined first middle
    tag.next_ne lower step₀
  have tagged₁ := r.next first step₀
  have lower₂ := r.advance_below geTwoDefined noGapDefined uniqueDefined tagged₁ middle
    tag.next_two_ne lower₁ step₁
  have tagged₂ := r.next tagged₁ step₁
  have lower₃ := r.advance_below geTwoDefined noGapDefined uniqueDefined tagged₂ middle
    tag.next_three_ne lower₂ step₂
  have tagged₃ := r.next tagged₂ step₂
  exact tag.next_four_ne (r.unique geTwoDefined noGapDefined uniqueDefined tagged₃ middle ⟨lower₃, upper⟩).symm

/-- The cardinal contradiction for a last tower size below `σ²U`. Clients
derive that last size and comparison from denial of their precise Infinity
sentence, and separately prove the two represented-map bounds. -/
theorem contradiction (geTwoDefined : admissible r.GeTwoProperty)
    (shiftDefined : admissible r.ShiftProperty) (noGapDefined : admissible r.NoGapProperty)
    (uniqueDefined : admissible r.UniqueProperty) (universalSet : V)
    (comparison : ∀ a b, o.below a b ∨ o.below b a)
    (powerBound : o.below (o.power (o.singletonIterate 2 universalSet))
      (o.singletonIterate 2 universalSet))
    (graphBound : o.below (o.singletonIterate 2 universalSet) (o.powerIterate 3 universalSet))
    {tau : V} {tag : Tag} (tagged : r.holds tau tag)
    (tauBound : o.below tau (o.singletonIterate 2 universalSet))
    (terminal : ∀ e, o.Exp tau e → ¬o.below e (o.singletonIterate 2 universalSet)) : False := by
  have powerTagged := r.power_holds shiftDefined tagged
  have powerBelow : o.below (o.power tau) (o.singletonIterate 2 universalSet) :=
    o.below_trans (o.power_below tauBound) powerBound
  have collapse : o.below (o.power tau) tau := by
    rcases r.noGap geTwoDefined noGapDefined tagged powerTagged with lower | ⟨e, he, lower⟩
    · exact lower
    · exact False.elim (terminal e he (o.below_trans lower powerBelow))
  obtain ⟨y, lower, upper⟩ := o.singleton_preimage tauBound
  have exponential : o.Exp tau (o.power y) := ⟨y, ⟨lower, upper⟩, o.same_refl _⟩
  have notBound : ¬o.below (o.power tau) (o.singletonIterate 3 universalSet) := by
    intro bound
    have lifted : o.below (o.singleton (o.power y))
        (o.singleton (o.singletonIterate 2 universalSet)) :=
      o.below_trans (o.exchange_forward y) (o.below_trans (o.power_below upper) bound)
    exact terminal _ exponential (o.singleton_reflect lifted)
  have reverse : o.below (o.singletonIterate 3 universalSet) (o.power tau) := by
    rcases comparison (o.power tau) (o.singletonIterate 3 universalSet) with lower | upper
    · exact False.elim (notBound lower)
    · exact upper
  let a₀ := o.singletonIterate 3 (o.power tau)
  let a₁ := o.power (o.singletonIterate 2 (o.power tau))
  let a₂ := o.power (o.singleton (o.powerIterate 2 tau))
  let a₃ := o.powerIterate 4 tau
  let b := o.singletonIterate 3 tau
  have step₀ : o.Exp a₀ a₁ := o.exp_self _
  have step₁ : o.Exp a₁ a₂ :=
    ⟨o.singleton (o.powerIterate 2 tau), o.same_symm (o.exchange_iterate 2 (o.power tau)), o.same_refl _⟩
  have step₂ : o.Exp a₂ a₃ :=
    ⟨o.powerIterate 3 tau, o.same_symm (o.exchange (o.powerIterate 2 tau)), o.same_refl _⟩
  have lowerWindow : o.below a₀ b := o.singletonIterate_below 3 collapse
  have upperWindow : o.below b a₃ :=
    o.below_trans (o.singletonIterate_below 3 tauBound)
      (o.below_trans (o.singletonIterate_below 3 graphBound)
        (o.below_trans (o.exchange_iterates 3 3 universalSet).1 (o.powerIterate_below 3 reverse)))
  exact r.window_contradiction geTwoDefined noGapDefined uniqueDefined
    (r.singletonIterate_holds shiftDefined 3 powerTagged)
    (r.singletonIterate_holds shiftDefined 3 tagged) step₀ step₁ step₂ lowerWindow upperWindow

end Relation
end OpenTuring.SetTheory.Cardinal.ExponentialTower
