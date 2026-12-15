module
public import OpenTuring.SetTheory.Membership.Context

/-! Total internal function graphs for a caller-selected pair encoding.
The pair may differ from Kuratowski's construction; injectivity is required
exactly in the graph decoding lemmas that use it. -/
@[expose] public section

namespace OpenTuring.SetTheory.Membership
open OpenTuring.Logic.FirstOrder.Internal

variable {V : Type u} {E : V → V → Prop} {pair : V → V → V}

structure TotalGraph (E : V → V → Prop) (pair : V → V → V) (graph : V) : Prop where
  total : ∀ x, ∃ y, E (pair x y) graph
  unique : ∀ x y z, E (pair x y) graph → E (pair x z) graph → y = z
  onlyPairs : ∀ p, E p graph → ∃ x y, pair x y = p

noncomputable def TotalGraph.value {graph : V} (h : TotalGraph E pair graph) (x : V) : V :=
  (h.total x).choose

theorem TotalGraph.value_spec {graph : V} (h : TotalGraph E pair graph) (x : V) :
    E (pair x (h.value x)) graph := (h.total x).choose_spec

theorem TotalGraph.value_eq {graph x y : V} (h : TotalGraph E pair graph)
    (member : E (pair x y) graph) : h.value x = y :=
  h.unique x (h.value x) y (h.value_spec x) member

theorem TotalGraph.ext (extensional : Extensional E) {a b : V}
    (first : TotalGraph E pair a) (second : TotalGraph E pair b)
    (same : ∀ x, first.value x = second.value x) : a = b := by
  apply extensional a b
  intro p
  constructor
  · intro hp
    obtain ⟨x, y, rfl⟩ := first.onlyPairs p hp
    have value := first.value_eq hp
    rw [same x] at value
    exact value ▸ second.value_spec x
  · intro hp
    obtain ⟨x, y, rfl⟩ := second.onlyPairs p hp
    have value := second.value_eq hp
    rw [←same x] at value
    exact value ▸ first.value_spec x

def FunctionGraph (E : V → V → Prop) (pair : V → V → V) (f : V → V) (graph : V) : Prop :=
  ∀ p, E p graph ↔ ∃ x, pair x (f x) = p

theorem FunctionGraph.totalGraph
    (injective : ∀ {x y x' y'}, pair x y = pair x' y' → x = x' ∧ y = y')
    {f : V → V} {graph : V} (spec : FunctionGraph E pair f graph) : TotalGraph E pair graph := by
  refine ⟨fun x => ⟨f x, (spec _).mpr ⟨x, rfl⟩⟩, ?_, ?_⟩
  · intro x y z hy hz
    obtain ⟨a, first⟩ := (spec _).mp hy
    obtain ⟨b, second⟩ := (spec _).mp hz
    obtain ⟨rfl, sameY⟩ := injective first
    obtain ⟨rfl, sameZ⟩ := injective second
    exact sameY.symm.trans sameZ
  · intro p hp
    obtain ⟨x, same⟩ := (spec p).mp hp
    exact ⟨x, f x, same⟩

def CharacteristicMember (E : V → V → Prop) (pair : V → V → V)
    (yes no domain p : V) : Prop :=
  ∃ x, (E x domain ∧ pair x yes = p) ∨ (¬E x domain ∧ pair x no = p)

def CharacteristicGraph (E : V → V → Prop) (pair : V → V → V)
    (yes no domain graph : V) : Prop :=
  ∀ p, E p graph ↔ CharacteristicMember E pair yes no domain p

theorem CharacteristicGraph.unique (extensional : Extensional E) {yes no domain a b : V}
    (first : CharacteristicGraph E pair yes no domain a)
    (second : CharacteristicGraph E pair yes no domain b) : a = b :=
  extensional a b (fun x => (first x).trans (second x).symm)

theorem CharacteristicGraph.value
    (injective : ∀ {x y x' y'}, pair x y = pair x' y' → x = x' ∧ y = y')
    {yes no domain graph x y : V} (spec : CharacteristicGraph E pair yes no domain graph) :
    E (pair x y) graph ↔ (E x domain ∧ yes = y) ∨ (¬E x domain ∧ no = y) := by
  constructor
  · intro member
    obtain ⟨z, branch⟩ := (spec _).mp member
    rcases branch with ⟨hz, same⟩ | ⟨hz, same⟩
    · obtain ⟨rfl, value⟩ := injective same
      exact .inl ⟨hz, value⟩
    · obtain ⟨rfl, value⟩ := injective same
      exact .inr ⟨hz, value⟩
  · intro branch
    apply (spec _).mpr
    rcases branch with ⟨member, rfl⟩ | ⟨missing, rfl⟩
    · exact ⟨x, .inl ⟨member, rfl⟩⟩
    · exact ⟨x, .inr ⟨missing, rfl⟩⟩

theorem CharacteristicGraph.totalGraph
    (injective : ∀ {x y x' y'}, pair x y = pair x' y' → x = x' ∧ y = y')
    {yes no domain graph : V} (spec : CharacteristicGraph E pair yes no domain graph) :
    TotalGraph E pair graph := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases member : E x domain
    · exact ⟨yes, (spec.value injective).mpr (.inl ⟨member, rfl⟩)⟩
    · exact ⟨no, (spec.value injective).mpr (.inr ⟨member, rfl⟩)⟩
  · intro x y z first second
    rcases (spec.value injective).mp first with ⟨member, rfl⟩ | ⟨missing, rfl⟩
    · rcases (spec.value injective).mp second with ⟨_, same⟩ | ⟨missing, _⟩
      · exact same
      · exact (missing member).elim
    · rcases (spec.value injective).mp second with ⟨member, _⟩ | ⟨_, same⟩
      · exact (missing member).elim
      · exact same
  · intro p hp
    obtain ⟨x, branch⟩ := (spec p).mp hp
    exact branch.elim (fun h => ⟨x, yes, h.2⟩) (fun h => ⟨x, no, h.2⟩)

theorem CharacteristicGraph.injective (extensional : Extensional E)
    (injective : ∀ {x y x' y'}, pair x y = pair x' y' → x = x' ∧ y = y')
    {yes no a b graph : V} (distinct : yes ≠ no)
    (first : CharacteristicGraph E pair yes no a graph)
    (second : CharacteristicGraph E pair yes no b graph) : a = b := by
  have included {a b graph : V} (first : CharacteristicGraph E pair yes no a graph)
      (second : CharacteristicGraph E pair yes no b graph) : Subset E a b := by
    intro x hx
    have value : E (pair x yes) graph := (first.value injective).mpr (.inl ⟨hx, rfl⟩)
    exact ((second.value injective).mp value).elim And.left (fun h => (distinct h.2.symm).elim)
  exact Subset.antisymm extensional (included first second) (included second first)

end OpenTuring.SetTheory.Membership
