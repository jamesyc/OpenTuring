module
public import OpenTuring.Calculus.GuardedHull
public import OpenTuring.Calculus.SevenHead.Generic.RestrictedImplication
public import OpenTuring.Arithmetic.NativePA.Hilbert
public import OpenTuring.Calculus.SevenHead.Internal.Model

/-! Derive the bundled axiom using only ordered implication and
detachment on the three separate premises. The proof works in any
definable target closed under the indicated rules, including for
derivations of nonstandard length. -/
@[expose] public section
namespace OpenTuring.Calculus.GuardedHull
open OpenTuring.Arithmetic.NativePA OpenTuring.Calculus.SevenHead
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

private def combine {X : Type*} {I : X → X → X} {le : X → X → Prop} {P : X → Type*}
    (r : RestrictedImplication.Rules I le P) {a v u f : X}
    (ha : P a) (hv : P v) (no : P (I u f)) : P (I (I a (I v u)) f) :=
  let ident (x : X) := r.mp (r.mp (RestrictedImplication.s r x (I x x) x)
    (RestrictedImplication.k r x (I x x))) (RestrictedImplication.k r x x)
  let applyTo {x : X} (hx : P x) (y : X) :=
    r.mp (r.mp (RestrictedImplication.exchange r (I x y) x y) (ident (I x y))) hx
  let comp {x y z : X} (xy : P (I x y)) (yz : P (I y z)) :=
    r.mp (r.mp (RestrictedImplication.composition r x y z) xy) yz
  comp (comp (applyTo ha (I v u)) (applyTo hv u)) no

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {P : V → Prop}

/-- The final line is the halt code 1. The constant 2 remains the
consequent of numerical negation throughout the derivation. -/
abbrev Refutable (A : Type) [ORingStructure A] [A↓[ℒₒᵣ] ⊧* 𝗣𝗔] : Prop :=
  Hilbert.Derives AxiomAt cI cQ (1 : A)

open OpenTuring.Internal

theorem left_lt (x y : V) : x < cI x y :=
  lt_of_le_of_lt (le_trans (le_cantor_right y x) (le_four_mul _)) (lt_add_of_pos_right _ (by simp))

theorem right_lt (x y : V) : y < cI x y :=
  lt_of_le_of_lt (le_trans (le_cantor_left y x) (le_four_mul _)) (lt_add_of_pos_right _ (by simp))

/-- The common Hilbert rules without any witness axiom. -/
structure BasicRules (P : V → Prop) : Prop where
  zero : P 0
  ordered : ∀ a d h u, u ≤ d → P (cAxA7 a d h u)
  dist : ∀ a d h, P (distribution a d h)
  mp : ∀ {a b}, P (cI a b) → P a → P b
  gen : ∀ x {p}, P p → P (cQ x p)

/-- The canonical construction needs only the original guarded bundle.
No congruence premise is required at a collision. -/
structure Rules (P : V → Prop) extends BasicRules P where
  guarded : ∀ {a d h}, a ≠ d → a ≠ h → P (bundled a d h)

/-- A presentation emitting three entries separately. -/
structure SplitRules (P : V → Prop) extends BasicRules P where
  congr : ∀ a d h, P (congruence a d h)
  vac : ∀ {a d h}, a ≠ d → a ≠ h → P (vacuity a d h)
  hull : ∀ {a d h}, a ≠ d → a ≠ h → P (gate a d h)

def BasicRules.implication (R : BasicRules P) :
    RestrictedImplication.Rules cI (· ≤ ·) (fun x => PLift (P x)) where
  mp first second := ⟨R.mp first.down second.down⟩
  row d h a u le := ⟨R.ordered a d h u le⟩
  refl _ := le_rfl
  boundLeft b le := le_trans le (left_lt _ b).le
  boundRight a le := le_trans le (right_lt a _).le

theorem bundle (r : RestrictedImplication.Rules cI (· ≤ ·) (fun x => PLift (P x)))
    {a d h : V} (ha : P (congruence a d h)) (hv : P (vacuity a d h)) (no : P (gate a d h)) :
    P (bundled a d h) :=
  (combine r (u := core a d h) (f := 1+1) ⟨ha⟩ ⟨hv⟩ ⟨no⟩).down

/-- Packaging the split entries uses only ordered A7 and detachment. -/
theorem SplitRules.toRules (R : SplitRules P) : Rules P where
  toBasicRules := R.toBasicRules
  guarded ad ah := bundle R.implication (R.congr _ _ _) (R.vac ad ah) (R.hull ad ah)

theorem eliminate (defined : ℒₒᵣ-predicate P)
    (R : Rules P)
    {p : V} (proof : Hilbert.Derives AxiomAt cI cQ p) : P p := by
  refine Hilbert.eliminate defined ?_ R.mp R.gen proof
  intro x ax
  rcases ax with rfl | ⟨a,d,h,u,le,rfl⟩ | ⟨a,d,h,rfl⟩ | ⟨a,d,h,ad,ah,rfl⟩
  · exact R.zero
  · exact R.ordered a d h u le
  · exact R.dist a d h
  · exact R.guarded ad ah

end OpenTuring.Calculus.GuardedHull
