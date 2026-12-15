module
public import OpenTuring.SetTheory.Membership.Bijection

/-! Cantorian and strongly Cantorian sets over an arbitrary membership relation.

The properties and graph lemmas are independent of a base set theory. Pairing,
extensionality and singleton-image existence are passed precisely where used.
No axiom of choice or well-orderability condition is included. -/
@[expose] public section

namespace OpenTuring.SetTheory.Cantorian
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.Logic.FirstOrder.Internal

variable {V : Type u} {E : V → V → Prop}

/-- The set of singleton sets of members of `a`; all witnesses are internal. -/
def SingletonImage (E : V → V → Prop) (a image : V) : Prop :=
  ∀ y, E y image ↔ ∃ x, E x a ∧ Pair E x x y

/-- Exactly the graph of the singleton map restricted to `a`. -/
def SingletonGraph (E : V → V → Prop) (a graph : V) : Prop :=
  ∀ p, E p graph ↔ ∃ x, E x a ∧ ∃ y, Pair E x x y ∧ OrderedPair E x y p

/-- An internal bijection from `a` to its singleton image exists. -/
def IsCantorian (E : V → V → Prop) (a : V) : Prop :=
  ∃ image, SingletonImage E a image ∧ ∃ graph, Bijection E a image graph

/-- The restricted singleton map itself is represented by a set graph. -/
def IsStronglyCantorian (E : V → V → Prop) (a : V) : Prop :=
  ∃ graph, SingletonGraph E a graph

/-- Full CS: every Cantorian set is strongly Cantorian. -/
def Axiom (E : V → V → Prop) : Prop :=
  ∀ a, IsCantorian E a → IsStronglyCantorian E a

theorem SingletonImage.unique (extensional : Extensional E) {source a b : V}
    (first : SingletonImage E source a) (second : SingletonImage E source b) : a = b :=
  extensional a b (fun x => (first x).trans (second x).symm)

theorem SingletonImage.element {source image x singleton : V}
    (spec : SingletonImage E source image) (single : Pair E x x singleton) :
    E singleton image ↔ E x source := by
  constructor
  · intro member
    obtain ⟨y, hy, other⟩ := (spec singleton).mp member
    have same : x = y := ((other x).mp ((single x).mpr (.inl rfl))).elim id id
    exact same.symm ▸ hy
  · intro member
    exact (spec singleton).mpr ⟨x, member, single⟩

theorem SingletonImage.injective (extensional : Extensional E) (pairs : Pairing E)
    {a b image : V} (first : SingletonImage E a image) (second : SingletonImage E b image) : a = b := by
  apply extensional a b
  intro x
  obtain ⟨singleton, single⟩ := pairs x x
  exact (first.element single).symm.trans (second.element single)

theorem SingletonGraph.value (pairs : Pairing E) {a graph x y : V}
    (spec : SingletonGraph E a graph) : At E graph x y ↔ E x a ∧ Pair E x x y := by
  constructor
  · rintro ⟨p, member, pair⟩
    obtain ⟨x', hx', y', singleton, pair'⟩ := (spec p).mp member
    obtain ⟨rfl, rfl⟩ := orderedPair_injective pair pair'
    exact ⟨hx', singleton⟩
  · rintro ⟨member, singleton⟩
    obtain ⟨p, pair⟩ := orderedPair_exists pairs x y
    exact ⟨p, (spec p).mpr ⟨x, member, y, singleton, pair⟩, pair⟩

theorem SingletonGraph.functionOn (extensional : Extensional E) (pairs : Pairing E)
    {a graph : V} (spec : SingletonGraph E a graph) : FunctionOn E graph a := by
  constructor
  · intro x member
    obtain ⟨y, singleton⟩ := pairs x x
    refine ⟨y, (spec.value pairs).mpr ⟨member, singleton⟩, ?_⟩
    intro z hz
    exact pair_unique extensional ((spec.value pairs).mp hz).2 singleton
  · intro p member
    obtain ⟨x, hx, y, _, pair⟩ := (spec p).mp member
    exact ⟨x, y, hx, pair⟩

theorem SingletonGraph.bijection (extensional : Extensional E) (pairs : Pairing E)
    {a image graph : V} (imageSpec : SingletonImage E a image)
    (graphSpec : SingletonGraph E a graph) : Bijection E a image graph := by
  refine ⟨⟨graphSpec.functionOn extensional pairs, ?_, ?_⟩, ?_⟩
  · intro x y value
    obtain ⟨member, singleton⟩ := (graphSpec.value pairs).mp value
    exact (imageSpec y).mpr ⟨x, member, singleton⟩
  · intro x z y first second
    have hx := ((graphSpec.value pairs).mp first).2
    have hz := ((graphSpec.value pairs).mp second).2
    exact ((hz x).mp ((hx x).mpr (.inl rfl))).elim id id
  · intro y member
    obtain ⟨x, hx, singleton⟩ := (imageSpec y).mp member
    exact ⟨x, hx, (graphSpec.value pairs).mpr ⟨hx, singleton⟩⟩

/-- Strong Cantorianity implies Cantorianity under only the displayed set operations. -/
theorem IsStronglyCantorian.isCantorian (extensional : Extensional E) (pairs : Pairing E)
    {a : V} (image : ∃ image, SingletonImage E a image) (h : IsStronglyCantorian E a) :
    IsCantorian E a := by
  obtain ⟨graph, graphSpec⟩ := h
  obtain ⟨image, imageSpec⟩ := image
  exact ⟨image, imageSpec, graph, graphSpec.bijection extensional pairs imageSpec⟩

/-- A bijection in the opposite direction suffices when its inverse set graph exists. -/
theorem isCantorian_of_reverseBijection (pairs : Pairing E) {a image graph inverse : V}
    (imageSpec : SingletonImage E a image) (bijection : Bijection E image a graph)
    (reversal : InverseGraph E graph inverse) : IsCantorian E a :=
  ⟨image, imageSpec, inverse, bijection.inverse pairs reversal⟩

end OpenTuring.SetTheory.Cantorian
