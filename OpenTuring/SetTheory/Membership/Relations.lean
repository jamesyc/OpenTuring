module

/-! Basic predicates for a membership relation, and laws for pair codes.
No particular set theory, arithmetic, or run history is assumed. Existence
of ordered pairs uses supplied Pairing. The declaration namespaces are
retained for existing callers. -/

@[expose] public section

namespace OpenTuring.SetTheory.Arithmetic
section InternalSets
variable {V : Type u} (E : V → V → Prop)
/-- The empty set has no members. -/
def Empty (a : V) : Prop := ∀ x, ¬ E x a

/-- The unordered pair of two sets, allowing equal operands. -/
def Pair (a b p : V) : Prop := ∀ x, E x p ↔ x = a ∨ x = b
/-- Kuratowski ordered pair, the set containing the singleton and unordered pair. -/
def OrderedPair (a b p : V) : Prop :=
 ∃ aa ab, Pair E a a aa ∧ Pair E a b ab ∧ Pair E aa ab p
/-- The set of ordered pairs `f` contains the pair with input `x` and output `y`. -/
def At (f x y : V) : Prop := ∃ p, E p f ∧ OrderedPair E x y p
/-- The function and its domain are elements of the model, not external maps. -/
def FunctionOn (f domain : V) : Prop :=
 (∀ x, E x domain → ∃ y, At E f x y ∧ ∀ z, At E f x z → z = y) ∧
 (∀ p, E p f → ∃ x y, E x domain ∧ OrderedPair E x y p)

end InternalSets
end OpenTuring.SetTheory.Arithmetic

namespace OpenTuring.Logic.FirstOrder.Internal

open OpenTuring.SetTheory.Arithmetic

variable {V : Type u} {E : V → V → Prop}

def Extensional (E : V → V → Prop) : Prop :=
  ∀ a b, (∀ x, E x a ↔ E x b) → a = b

theorem pair_unique (he : Extensional E) {a b p q : V} (hp : Pair E a b p) (hq : Pair E a b q) :
    p = q :=
  he p q fun x => (hp x).trans (hq x).symm

theorem orderedPair_exists (pairs : ∀ a b, ∃ p, Pair E a b p) (a b : V) :
    ∃ p, OrderedPair E a b p := by
  obtain ⟨aa, haa⟩ := pairs a a
  obtain ⟨ab, hab⟩ := pairs a b
  obtain ⟨p, hp⟩ := pairs aa ab
  exact ⟨p, aa, ab, haa, hab, hp⟩

theorem orderedPair_unique (he : Extensional E) {a b p q : V}
    (hp : OrderedPair E a b p) (hq : OrderedPair E a b q) : p = q := by
  obtain ⟨aa, ab, haa, hab, hp⟩ := hp
  obtain ⟨aa', ab', haa', hab', hq⟩ := hq
  cases pair_unique he haa haa'
  cases pair_unique he hab hab'
  exact pair_unique he hp hq

private theorem orderedPair_intersection {a b p x : V} (h : OrderedPair E a b p) :
    (∀ y, E y p → E x y) ↔ x = a := by
  obtain ⟨aa, ab, haa, hab, hp⟩ := h
  constructor
  · intro hall
    exact ((haa x).mp (hall aa ((hp aa).mpr (Or.inl rfl)))).elim id id
  · rintro rfl y hy
    rcases (hp y).mp hy with rfl | rfl
    · exact (haa x).mpr (Or.inl rfl)
    · exact (hab x).mpr (Or.inl rfl)

private theorem orderedPair_union {a b p x : V} (h : OrderedPair E a b p) :
    (∃ y, E y p ∧ E x y) ↔ x = a ∨ x = b := by
  obtain ⟨aa, ab, haa, hab, hp⟩ := h
  constructor
  · rintro ⟨y, hy, hx⟩
    rcases (hp y).mp hy with rfl | rfl
    · exact Or.inl (((haa x).mp hx).elim id id)
    · exact (hab x).mp hx
  · exact fun h => ⟨ab, (hp ab).mpr (Or.inr rfl), (hab x).mpr h⟩

theorem orderedPair_injective {a b c d p : V}
    (h₁ : OrderedPair E a b p) (h₂ : OrderedPair E c d p) : a = c ∧ b = d := by
  have first : a = c :=
    (orderedPair_intersection h₂).mp ((orderedPair_intersection h₁).mpr rfl)
  subst c
  have bIn : b = a ∨ b = d :=
    (orderedPair_union h₂).mp ((orderedPair_union h₁).mpr (Or.inr rfl))
  have dIn : d = a ∨ d = b :=
    (orderedPair_union h₁).mp ((orderedPair_union h₂).mpr (Or.inr rfl))
  exact ⟨rfl, bIn.elim (fun eq => dIn.elim (fun h => eq.trans h.symm) Eq.symm) id⟩

end OpenTuring.Logic.FirstOrder.Internal
