module
public import OpenTuring.Calculus.Applicative.Splitting

/-! A countable sequence of the proved finite splitting steps produces an
actual proper congruence in the external metatheory. This theorem is not an
arithmetized finite-satisfaction argument: its relation is a Lean predicate,
and it uses ordinary metatheoretic choice to select the successive relations.
-/
@[expose] public section

namespace OpenTuring.Calculus.Applicative.Splitting

structure Stage {A : Type u} (s : Signature A) where
  relation : A → A → Prop
  congruence : Congruence s relation
  laws : PositiveLaws s relation
  proper : Proper relation

namespace Stage
variable {A : Type u} {s : Signature A}

theorem extension_exists (current : Stage s) (pair : A × A) :
    ∃ next : Stage s, Below current.relation next.relation ∧ Split s next.relation pair.1 pair.2 := by
  obtain ⟨U,contains,congruence,laws,proper,_,split⟩ :=
    finite_split current.congruence current.laws current.proper [pair]
  exact ⟨⟨U,congruence,laws,proper⟩,contains,split pair (by simp)⟩

noncomputable def next (current : Stage s) (pair : A × A) : Stage s :=
  Classical.choose (extension_exists current pair)

theorem next_contains (current : Stage s) (pair : A × A) :
    Below current.relation (current.next pair).relation :=
  (Classical.choose_spec (extension_exists current pair)).1

theorem next_splits (current : Stage s) (pair : A × A) :
    Split s (current.next pair).relation pair.1 pair.2 :=
  (Classical.choose_spec (extension_exists current pair)).2

noncomputable def sequence (initial : Stage s) (enumeration : Nat → A × A) : Nat → Stage s
  | 0 => initial
  | n+1 => (sequence initial enumeration n).next (enumeration n)

theorem sequence_step (initial : Stage s) (enumeration : Nat → A × A) (n : Nat) :
    Below (sequence initial enumeration n).relation (sequence initial enumeration (n+1)).relation :=
  next_contains _ _

theorem sequence_mono (initial : Stage s) (enumeration : Nat → A × A) {n m : Nat} (le : n ≤ m) :
    Below (sequence initial enumeration n).relation (sequence initial enumeration m).relation := by
  induction le with
  | refl => exact fun {_} {_} h => h
  | @step m le ih => exact fun {_} {_} h => sequence_step initial enumeration m (ih h)

def union (initial : Stage s) (enumeration : Nat → A × A) (x y : A) : Prop :=
  ∃ n, (sequence initial enumeration n).relation x y

theorem union_contains (initial : Stage s) (enumeration : Nat → A × A) :
    Below initial.relation (union initial enumeration) := fun {_} {_} h => ⟨0,h⟩

theorem union_congruence (initial : Stage s) (enumeration : Nat → A × A) :
    Congruence s (union initial enumeration) where
  refl x := ⟨0,initial.congruence.refl x⟩
  sym := fun {_} {_} ⟨n,h⟩ => ⟨n,(sequence initial enumeration n).congruence.sym h⟩
  tr := by
    rintro x y z ⟨n,h⟩ ⟨m,k⟩
    exact ⟨max n m,(sequence initial enumeration (max n m)).congruence.tr
      (sequence_mono initial enumeration (Nat.le_max_left _ _) h)
      (sequence_mono initial enumeration (Nat.le_max_right _ _) k)⟩
  ap := by
    rintro x y u v ⟨n,h⟩ ⟨m,k⟩
    exact ⟨max n m,(sequence initial enumeration (max n m)).congruence.ap
      (sequence_mono initial enumeration (Nat.le_max_left _ _) h)
      (sequence_mono initial enumeration (Nat.le_max_right _ _) k)⟩

theorem union_laws (initial : Stage s) (enumeration : Nat → A × A) :
    PositiveLaws s (union initial enumeration) :=
  initial.laws.weaken (union_contains initial enumeration)

theorem union_separates (initial : Stage s) (enumeration : Nat → A × A) :
    ¬union initial enumeration (eye s) (K s (eye s)) := by
  rintro ⟨n,h⟩
  exact identity_ne_constant (sequence initial enumeration n).congruence
    (sequence initial enumeration n).laws (sequence initial enumeration n).proper h

theorem union_proper (initial : Stage s) (enumeration : Nat → A × A) :
    Proper (union initial enumeration) :=
  fun total => union_separates initial enumeration (total _ _)

theorem union_splits (initial : Stage s) (enumeration : Nat → A × A)
    (covers : ∀ x y, ∃ n, enumeration n = (x,y)) :
    ∀ x y, Split s (union initial enumeration) x y := by
  intro x y
  obtain ⟨n,at_pair⟩ := covers x y
  have split := (sequence initial enumeration n).next_splits (enumeration n)
  rw [at_pair] at split
  rcases split with equal | constant
  · exact .inl ⟨n+1,by simpa only [sequence,at_pair] using equal⟩
  · exact .inr (fun u v => ⟨n+1,by simpa only [sequence,at_pair,Project] using constant u v⟩)

end Stage

/-- A listing of argument pairs suffices for a simultaneous external splitting
of every pair. Original positive equations persist by relation inclusion. -/
theorem countable_split {A : Type u} {s : Signature A} {R : A → A → Prop}
    (congruence : Congruence s R) (laws : PositiveLaws s R) (proper : Proper R)
    (enumeration : Nat → A × A) (covers : ∀ x y, ∃ n, enumeration n = (x,y)) :
    ∃ U, Below R U ∧ Congruence s U ∧ PositiveLaws s U ∧ Proper U ∧
      ¬U (eye s) (K s (eye s)) ∧ ∀x y, Split s U x y := by
  let initial : Stage s := ⟨R,congruence,laws,proper⟩
  exact ⟨initial.union enumeration,initial.union_contains enumeration,
    initial.union_congruence enumeration,initial.union_laws enumeration,
    initial.union_proper enumeration,initial.union_separates enumeration,
    initial.union_splits enumeration covers⟩

end OpenTuring.Calculus.Applicative.Splitting
