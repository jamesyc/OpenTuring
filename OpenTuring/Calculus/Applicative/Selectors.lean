module
public import Std

/-! Equality testers and diagonal selectors in an applicative structure.

These are algebraic interfaces and proofs. Function representability and any
set-theoretic construction are supplied separately. No unrestricted external
function-space representation is assumed.
-/
@[expose] public section

namespace OpenTuring.Calculus.Applicative

/-- Application with a distinguished base and equality-testing functions. -/
structure Tester (V : Type u) where
  app : V → V → V
  base : V
  failure : V
  test : V → V
  yes : ∀ x z, app (app (test x) x) z = z
  no : ∀ x y, x ≠ y → ∀ z, app (app (test x) y) z = failure

namespace Tester

variable {V : Type u} (t : Tester V)

def first (f q : V) : V := t.test (t.app f (t.app q t.base))

def second (f q : V) : V :=
  t.test (t.app f (t.app (t.app (t.app f (t.first f q)) f) t.base))

def Condition (f q : V) : Prop :=
  t.app f (t.app q t.base) = t.app f (t.second f q)

def left (f q x : V) : V :=
  t.app (t.app (t.first f q) (t.app f (t.second f q))) (t.app f x)

def right (q x : V) : V := t.app q (t.test x)

def Law (f q : V) : Prop := ∀ x, t.left f q x = t.right q x

theorem left_of_condition {f q : V} (h : t.Condition f q) (x : V) :
    t.left f q x = t.app f x := by
  unfold left first
  change t.app (t.app (t.test _) _) _ = _
  rw [show t.app f (t.second f q) = t.app f (t.app q t.base) from h.symm]
  exact t.yes _ _

theorem left_of_not_condition {f q : V} (h : ¬t.Condition f q) (x : V) :
    t.left f q x = t.failure :=
  t.no _ _ h _

/-- This is a consequence of the two tester equations. -/
theorem equation_iff (f q x : V) :
    t.left f q x = t.right q x ↔
      (t.Condition f q → t.right q x = t.app f x) ∧
      (¬t.Condition f q → t.right q x = t.failure) := by
  classical
  by_cases h : t.Condition f q
  · simp only [h, true_implies, not_true_eq_false, false_implies, and_true]
    rw [t.left_of_condition h]
    exact eq_comm
  · simp only [h, false_implies, not_false_eq_true, true_implies, true_and]
    rw [t.left_of_not_condition h]
    exact eq_comm

theorem law_iff (f q : V) :
    t.Law f q ↔
      (t.Condition f q → ∀ x, t.right q x = t.app f x) ∧
      (¬t.Condition f q → ∀ x, t.right q x = t.failure) := by
  constructor
  · intro h
    exact ⟨fun hc x => ((t.equation_iff f q x).mp (h x)).1 hc,
      fun hc x => ((t.equation_iff f q x).mp (h x)).2 hc⟩
  · intro h x
    exact (t.equation_iff f q x).mpr ⟨fun hc => h.1 hc x, fun hc => h.2 hc x⟩

end Tester


/-- A tester whose base retrieves values from their testers. -/
structure Selector (V : Type u) extends Tester V where
  base_fixed : app base base = base
  retrieve : ∀ x z, app (app base (test x)) z = x
  point : V
  point_ne_base : point ≠ base

namespace Selector
variable {V : Type u} (s : Selector V)

/-- A tester cannot be the distinguished base in a nontrivial selector. -/
theorem test_ne_base (x : V) : s.test x ≠ s.base := by
  intro same
  have constant (z : V) : s.app s.base z = x := by
    simpa only [same, s.base_fixed] using s.retrieve x z
  have base_eq : s.base = x := by
    simpa only [s.base_fixed] using constant s.base
  have constant' (z : V) : s.app s.base z = s.base :=
    (constant z).trans base_eq.symm
  have identity := s.yes x s.point
  rw [same, constant' x, constant' s.point] at identity
  exact s.point_ne_base identity.symm

/-- Range membership is an external predicate here; represented range sets
are handled by the membership-model layer. -/
def InRange (f a : V) : Prop := ∃ x, s.app f x = a

def read (f a : V) : V := s.app f (s.test a)
def project (f a : V) : V := s.app f (s.app (s.app a f) s.base)
def sample (f x : V) : V := s.read f (s.project f (s.read f (s.app f x)))
def SampleIdentity (f : V) : Prop := ∀ x, s.sample f x = s.app f x

theorem read_in_range (f a : V) : s.InRange f (s.read f a) :=
  ⟨s.test a, rfl⟩

theorem project_in_range (f a : V) : s.InRange f (s.project f a) :=
  ⟨s.app (s.app a f) s.base, rfl⟩

theorem read_project_read {f : V} (identity : s.SampleIdentity f)
    {a : V} (member : s.InRange f a) : s.read f (s.project f (s.read f a)) = a := by
  obtain ⟨x, rfl⟩ := member
  exact identity x

/-- The sample identity forces the read map to be injective on the range. -/
theorem read_injective {f : V} (identity : s.SampleIdentity f)
    {a b : V} (ha : s.InRange f a) (hb : s.InRange f b)
    (same : s.read f a = s.read f b) : a = b := by
  have first := s.read_project_read identity ha
  have second := s.read_project_read identity hb
  rw [same] at first
  exact first.symm.trans second

/-- Its inverse witnesses also stay in the range. -/
theorem read_surjective {f : V} (identity : s.SampleIdentity f)
    {b : V} (member : s.InRange f b) :
    ∃ a, s.InRange f a ∧ s.read f a = b :=
  ⟨s.project f (s.read f b), s.project_in_range _ _, s.read_project_read identity member⟩

theorem condition_iff (f w : V) :
    s.toTester.Condition f w ↔ s.app f (s.app w s.base) = s.sample f (s.app w s.base) :=
  Iff.rfl

/-- If one sample fails, a represented singleton-case function is a diagonal
witness. Only its action at the base and at tester values is used. -/
theorem diagonal_of_failed_sample {f u w : V}
    (failed : s.sample f u ≠ s.app f u)
    (at_base : s.app w s.base = u)
    (elsewhere : ∀ h, h ≠ s.base → s.app w h = s.failure) :
    s.toTester.Law f w := by
  have off : ¬ s.toTester.Condition f w := by
    rw [s.condition_iff, at_base]
    exact fun h => failed h.symm
  intro x
  rw [s.toTester.left_of_not_condition off]
  exact (elsewhere _ (s.test_ne_base x)).symm

/-- Under the sample identity, a represented readback function is a diagonal
witness. Constructing that represented function is the separate range-lifting
step for a Cantorian set. -/
theorem diagonal_of_readback {f w : V} (identity : s.SampleIdentity f)
    (readback : ∀ h, s.app w h = s.app f (s.app (s.app s.base h) s.base)) :
    s.toTester.Law f w := by
  have on : s.toTester.Condition f w :=
    (s.condition_iff f w).mpr (identity _).symm
  intro x
  rw [s.toTester.left_of_condition on]
  change s.app f x = s.app w (s.test x)
  rw [readback, s.retrieve]

/-- The two explicit graph-construction obligations suffice for a diagonal
selector. Neither obligation assumes the diagonal equation itself. -/
theorem diagonal_exists
    (singleton_case : ∀ u, ∃ w, s.app w s.base = u ∧
      ∀ h, h ≠ s.base → s.app w h = s.failure)
    (range_readback : ∀ f, s.SampleIdentity f →
      ∃ w, ∀ h, s.app w h = s.app f (s.app (s.app s.base h) s.base))
    (f : V) : ∃ w, s.toTester.Law f w := by
  classical
  by_cases identity : s.SampleIdentity f
  · obtain ⟨w, spec⟩ := range_readback f identity
    exact ⟨w, s.diagonal_of_readback identity spec⟩
  · have failed : ∃ u, s.sample f u ≠ s.app f u := by
      apply Classical.byContradiction
      intro absent
      apply identity
      intro u
      apply Classical.byContradiction
      intro bad
      exact absent ⟨u, bad⟩
    obtain ⟨u, failed⟩ := failed
    obtain ⟨w, at_base, elsewhere⟩ := singleton_case u
    exact ⟨w, s.diagonal_of_failed_sample failed at_base elsewhere⟩

end Selector

/-- The composition operation and extensionality are independent of any
additional diagonal-selection principle. -/
structure Algebra (V : Type u) extends Selector V where
  composition : ∀ b a c,
    app (app (app point b) a) c = app (app b (test c)) (app a c)
  extensional : ∀ f g, (∀ x, app f x = app g x) → f = g

namespace Algebra
variable {V : Type u} (a : Algebra V)

theorem different_argument {f g : V} (different : f ≠ g) :
    ∃ x, a.app f x ≠ a.app g x := by
  classical
  apply Classical.byContradiction
  intro absent
  apply different
  apply a.extensional
  intro x
  apply Classical.byContradiction
  intro unequal
  exact absent ⟨x, unequal⟩

/-- A metatheoretic separating argument. This does not assert a represented
choice function in the object theory. -/
noncomputable def witness (f g : V) : V := by
  classical
  exact if same : f = g then a.base else Classical.choose (a.different_argument same)

theorem witness_separates (f g : V) :
    a.app f (a.witness f g) = a.app g (a.witness f g) → f = g := by
  intro at_witness
  classical
  by_cases same : f = g
  · exact same
  · have different := Classical.choose_spec (a.different_argument same)
    exact False.elim (different (by simpa only [witness, dite_eq_right same] using at_witness))

end Algebra

/-- An extensionality witness for an application operation. -/
def Separates {V : Type u} (app : V → V → V) (w : V → V → V) : Prop :=
  ∀ x y, app x (w x y) = app y (w x y) → x = y

/-- Changing every diagonal witness preserves the separating-witness property.
This explains why that property alone specifies no diagonal selection. -/
theorem separates_replace_diagonal {V : Type u} [DecidableEq V]
    {app : V → V → V} {w : V → V → V} (h : Separates app w) (d : V → V) :
    Separates app (fun x y => if x = y then d x else w x y) := by
  intro x y hx
  by_cases he : x = y
  · exact he
  · exact h x y (by simpa only [ite_eq_right he] using hx)


end OpenTuring.Calculus.Applicative
