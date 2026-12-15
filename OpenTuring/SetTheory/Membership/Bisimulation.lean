module

public import OpenTuring.SetTheory.Membership.RelationGraph

/-! Bisimulations of represented directed graphs.

The elementary relation laws do not assume external well-foundedness. Internal
well-foundedness below quantifies only over represented nonempty sets, and its
induction theorem requires a represented counterexample set explicitly.
-/

@[expose] public section
namespace OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Arithmetic

variable {V : Type u}

def BackForth (left right bridge : V → V → Prop) (x y : V) : Prop :=
  (∀ a, left a x → ∃ b, right b y ∧ bridge a b) ∧
    (∀ b, right b y → ∃ a, left a x ∧ bridge a b)

def Bisimulation (left right bridge : V → V → Prop) : Prop :=
  ∀ x y, bridge x y → BackForth left right bridge x y

namespace Bisimulation

theorem identity (relation : V → V → Prop) : Bisimulation relation relation Eq := by
  rintro x _ rfl
  exact ⟨fun a h => ⟨a, h, rfl⟩, fun a h => ⟨a, h, rfl⟩⟩

theorem converse {left right bridge : V → V → Prop}
    (valid : Bisimulation left right bridge) :
    Bisimulation right left (fun y x => bridge x y) := by
  intro y x h
  have original := valid x y h
  exact ⟨original.2, original.1⟩

theorem compose {left middle right first second : V → V → Prop}
    (leftValid : Bisimulation left middle first)
    (rightValid : Bisimulation middle right second) :
    Bisimulation left right (fun x z => ∃ y, first x y ∧ second y z) := by
  rintro x z ⟨y, firstEdge, secondEdge⟩
  constructor
  · intro a ax
    obtain ⟨b, byEdge, ab⟩ := (leftValid x y firstEdge).1 a ax
    obtain ⟨c, cz, bc⟩ := (rightValid y z secondEdge).1 b byEdge
    exact ⟨c, cz, b, ab, bc⟩
  · intro c cz
    obtain ⟨b, byEdge, bc⟩ := (rightValid y z secondEdge).2 c cz
    obtain ⟨a, ax, ab⟩ := (leftValid x y firstEdge).2 b byEdge
    exact ⟨a, ax, b, ab, bc⟩

theorem union {left right first second : V → V → Prop}
    (firstValid : Bisimulation left right first)
    (secondValid : Bisimulation left right second) :
    Bisimulation left right (fun x y => first x y ∨ second x y) := by
  intro x y edge
  rcases edge with firstEdge | secondEdge
  · have h := firstValid x y firstEdge
    exact ⟨fun a ax => by obtain ⟨b, byEdge, ab⟩ := h.1 a ax; exact ⟨b, byEdge, .inl ab⟩,
      fun b byEdge => by obtain ⟨a, ax, ab⟩ := h.2 b byEdge; exact ⟨a, ax, .inl ab⟩⟩
  · have h := secondValid x y secondEdge
    exact ⟨fun a ax => by obtain ⟨b, byEdge, ab⟩ := h.1 a ax; exact ⟨b, byEdge, .inr ab⟩,
      fun b byEdge => by obtain ⟨a, ax, ab⟩ := h.2 b byEdge; exact ⟨a, ax, .inr ab⟩⟩

theorem congr {left right bridge left' right' bridge' : V → V → Prop}
    (valid : Bisimulation left right bridge)
    (leftEq : ∀ a b, left a b ↔ left' a b)
    (rightEq : ∀ a b, right a b ↔ right' a b)
    (bridgeEq : ∀ a b, bridge a b ↔ bridge' a b) :
    Bisimulation left' right' bridge' := by
  intro x y h
  have original := valid x y ((bridgeEq x y).mpr h)
  constructor
  · intro a ax
    obtain ⟨b, byEdge, ab⟩ := original.1 a ((leftEq a x).mpr ax)
    exact ⟨b, (rightEq b y).mp byEdge, (bridgeEq a b).mp ab⟩
  · intro b byEdge
    obtain ⟨a, ax, ab⟩ := original.2 b ((rightEq b y).mpr byEdge)
    exact ⟨a, (leftEq a x).mp ax, (bridgeEq a b).mp ab⟩

end Bisimulation

def Bisimilar (E : V → V → Prop) (left right x y : V) : Prop :=
  ∃ bridge, Bisimulation (At E left) (At E right) (At E bridge) ∧ At E bridge x y

theorem Bisimilar.backForth {E : V → V → Prop} {left right x y : V}
    (related : Bisimilar E left right x y) :
    BackForth (At E left) (At E right) (Bisimilar E left right) x y := by
  obtain ⟨bridge, valid, roots⟩ := related
  have matching := valid x y roots
  constructor
  · intro a edge
    obtain ⟨b, target, bridgeEdge⟩ := matching.1 a edge
    exact ⟨b, target, bridge, valid, bridgeEdge⟩
  · intro b edge
    obtain ⟨a, source, bridgeEdge⟩ := matching.2 b edge
    exact ⟨a, source, bridge, valid, bridgeEdge⟩

/-- Every represented nonempty set has a predecessor-minimal member. -/
def InternallyWellFounded (E relation : V → V → Prop) : Prop :=
  ∀ source, (∃ x, E x source) →
    ∃ x, E x source ∧ ∀ y, E y source → ¬relation y x

namespace InternallyWellFounded
variable {E relation : V → V → Prop}

theorem induction (wellFounded : InternallyWellFounded E relation) {P : V → Prop}
    (counterexamples : ∃ source, ∀ x, E x source ↔ ¬P x)
    (step : ∀ x, (∀ y, relation y x → P y) → P x) : ∀ x, P x := by
  classical
  obtain ⟨source, members⟩ := counterexamples
  intro x
  apply Classical.byContradiction
  intro bad
  obtain ⟨minimal, inside, least⟩ := wellFounded source ⟨x, (members x).mpr bad⟩
  apply (members minimal).mp inside
  apply step minimal
  intro y predecessor
  apply Classical.byContradiction
  intro badY
  exact least y ((members y).mpr badY) predecessor

theorem irrefl (pairs : Pairing E) (wellFounded : InternallyWellFounded E relation)
    (x : V) : ¬relation x x := by
  obtain ⟨single, members⟩ := pairs x x
  obtain ⟨minimal, inside, least⟩ := wellFounded single ⟨x, (members x).mpr (.inl rfl)⟩
  have same : minimal = x := ((members minimal).mp inside).elim id id
  subst minimal
  exact least x ((members x).mpr (.inl rfl))

theorem empty (E : V → V → Prop) : InternallyWellFounded E (fun _ _ => False) := by
  rintro source ⟨x, member⟩
  exact ⟨x, member, fun _ _ h => h⟩

theorem subrelation {smaller : V → V → Prop}
    (wellFounded : InternallyWellFounded E relation)
    (included : ∀ x y, smaller x y → relation x y) : InternallyWellFounded E smaller := by
  intro source nonempty
  obtain ⟨x, member, least⟩ := wellFounded source nonempty
  exact ⟨x, member, fun y hy edge => least y hy (included y x edge)⟩

end InternallyWellFounded
end OpenTuring.SetTheory.Membership
