module
public import NFCS149.Calculus
public import OpenTuring.Calculus.Applicative.RowAlgebra

/-! The positive numerical applicative algebra is derived from the six literal
ordinary rows. The guarded zero exceptions are proved separately. The proof
uses the NF132 algebraic construction without assuming semantic consequences
of NF or Cantorian Sets.
-/
@[expose] public section

namespace NFCS149.Interpretation.NumericalAlgebra
open NFCS149.Calculus
open OpenTuring.Calculus.BinaryImplication
open OpenTuring.Calculus.Applicative

local infixl:70 " ⋆ " => I

/-- The literal constructors and their cache guard. Unlike the internal
presentation, this instance uses standard derivations in the machine calculus. -/
def primitive : RowAlgebra.Primitive Nat := ⟨I,E⟩
abbrev PositiveCode (x : Nat) := 0 < x

instance ordinaryRows : RowAlgebra.OrdinaryRows primitive PositiveCode Rel where
  one_positive := by decide
  app_left x y h := Nat.lt_of_lt_of_le h (atom_left_le x y)
  app_right x y h := Nat.lt_of_lt_of_le h (atom_right_le x y)
  imp_positive := imp_pos
  reflexivity := rel_refl
  fork _ _ _ := rel_fork
  apply _ _ _ := rel_apply
  constant a _ := rel_konst a
  tester a b c hc same := by
    have row := generated_row .tester a b c ⟨hc,by intro h; cases h⟩
    rw [value_tester] at row
    exact generated_mp row same
  lens x y u hx := by
    have row := generated_row .extensional u y x ⟨hx,by intro h; cases h⟩
    rw [value_extensional] at row
    exact row
  composition c b x hx := by
    have row := generated_row .composition b c x ⟨hx,by intro h; cases h⟩
    rw [value_composition] at row
    exact row

def K (x : Nat) := primitive.constant x
def D (x y : Nat) := primitive.test x y
def L (x y : Nat) := primitive.lens x y
def identity : Nat := primitive.identity
def base : Nat := primitive.base
def composition (c b : Nat) := primitive.composition c b
def auxiliary : Nat := primitive.auxiliary
def substitution : Nat := primitive.substitution
def tester : Nat := primitive.tester

theorem positive_left (x : Nat) {y : Nat} (h : 0 < y) : 0 < y ⋆ x :=
  ordinaryRows.app_left y x h
theorem positive_right (x : Nat) {y : Nat} (h : 0 < y) : 0 < x ⋆ y :=
  ordinaryRows.app_right x y h
theorem header_positive (x : Nat) : 0 < H x := ordinaryRows.imp_positive 0 x
theorem constant_positive (x : Nat) : 0 < K x :=
  RowAlgebra.constant_positive (s := primitive) (P := PositiveCode) (R := Rel) x
theorem tester_positive (x y : Nat) : 0 < D x y :=
  RowAlgebra.test_positive (s := primitive) (P := PositiveCode) (R := Rel) x y
theorem lens_positive (x y : Nat) : 0 < L x y :=
  RowAlgebra.lens_positive (s := primitive) (P := PositiveCode) (R := Rel) x y
theorem identity_positive : 0 < identity :=
  RowAlgebra.identity_positive (s := primitive) (P := PositiveCode) (R := Rel)
theorem base_positive : 0 < base :=
  RowAlgebra.base_positive (s := primitive) (P := PositiveCode) (R := Rel)
theorem composition_positive (c b : Nat) : 0 < composition c b :=
  RowAlgebra.composition_positive (s := primitive) (P := PositiveCode) (R := Rel) c b
theorem auxiliary_positive : 0 < auxiliary :=
  RowAlgebra.auxiliary_positive (s := primitive) (P := PositiveCode) (R := Rel)
theorem substitution_positive : 0 < substitution :=
  RowAlgebra.substitution_positive (s := primitive) (P := PositiveCode) (R := Rel)
theorem final_tester_positive : 0 < tester :=
  RowAlgebra.final_tester_positive (s := primitive) (P := PositiveCode) (R := Rel)

/-- Equality facts on the positive numeral domain, with their guards carried
through applications and transitivity. -/
structure Eqn (x y : Nat) : Prop where
  positive : 0 < x
  right : 0 < y
  relation : Rel x y

namespace Eqn
variable {x y z : Nat}

theorem toRows (h : Eqn x y) : RowAlgebra.Eqn primitive PositiveCode Rel x y :=
  ⟨h.positive,h.right,h.relation⟩
theorem ofRows (h : RowAlgebra.Eqn primitive PositiveCode Rel x y) : Eqn x y :=
  ⟨h.positive,h.right,h.relation⟩

theorem refl (h : 0 < x) : Eqn x x :=
  ofRows (RowAlgebra.Eqn.refl h)
theorem symm (h : Eqn x y) : Eqn y x := ofRows h.toRows.symm
theorem trans (h : Eqn x y) (g : Eqn y z) : Eqn x z :=
  ofRows (h.toRows.trans g.toRows)
theorem apply (h : Eqn x y) {a : Nat} (positive : 0 < a) : Eqn (x ⋆ a) (y ⋆ a) :=
  ofRows (h.toRows.apply (a := a) positive)
end Eqn

theorem constant_law {x y : Nat} (hx : 0 < x) (_hy : 0 < y) : Eqn (K x ⋆ y) x :=
  Eqn.ofRows (RowAlgebra.constant_law (x := x) (y := y) hx _hy)

theorem tester_law {x y u : Nat} (same : Eqn x y) (hu : 0 < u) : Eqn (D y x ⋆ u) u :=
  Eqn.ofRows (RowAlgebra.tester_law (u := u) same.toRows hu)

theorem lens_law {x y u : Nat} (hx : 0 < x) :
    Eqn (L x y ⋆ (u ⋆ y)) (D x y ⋆ (u ⋆ x)) :=
  Eqn.ofRows (RowAlgebra.lens_law (x := x) (y := y) (u := u) hx)

theorem argument_congr {x y f : Nat} (same : Eqn x y) (hf : 0 < f) : Eqn (f ⋆ x) (f ⋆ y) :=
  Eqn.ofRows (RowAlgebra.argument_congr (f := f) same.toRows hf)

theorem application_congr {f g x y : Nat} (fg : Eqn f g) (xy : Eqn x y) :
    Eqn (f ⋆ x) (g ⋆ y) :=
  Eqn.ofRows (RowAlgebra.application_congr fg.toRows xy.toRows)

theorem identity_law {x : Nat} (hx : 0 < x) : Eqn (identity ⋆ x) x :=
  Eqn.ofRows (RowAlgebra.identity_law (x := x) hx)

theorem base_rel_zero : Rel base 0 :=
  RowAlgebra.base_rel_zero (s := primitive) (P := PositiveCode) (R := Rel)
theorem zero_rel_base : Rel 0 base :=
  RowAlgebra.zero_rel_base (s := primitive) (P := PositiveCode) (R := Rel)

theorem base_retrieves {x : Nat} (_hx : 0 < x) : Eqn (base ⋆ H x) (K x) :=
  Eqn.ofRows (RowAlgebra.base_retrieves (x := x) _hx)

/-- Argument zero uses its own law, not positive congruence. -/
theorem argument_zero {f : Nat} (hf : 0 < f) : Eqn (f ⋆ 0) (f ⋆ base) :=
  Eqn.ofRows (RowAlgebra.argument_zero (f := f) hf)

theorem primitive_composition {x c : Nat} (hx : 0 < x) (hc : 0 < c) (b : Nat) :
    Eqn (1 ⋆ c ⋆ b ⋆ x) (c ⋆ H x ⋆ (b ⋆ x)) :=
  Eqn.ofRows (RowAlgebra.primitive_composition (x := x) (c := c) hx hc b)

theorem composition_law {c x : Nat} (hc : 0 < c) (hx : 0 < x) (b : Nat) :
    Eqn (composition c b ⋆ x) (c ⋆ (b ⋆ x)) :=
  Eqn.ofRows (RowAlgebra.composition_law (c := c) (x := x) hc hx b)

theorem auxiliary_law {x : Nat} (hx : 0 < x) : Eqn (auxiliary ⋆ x) (composition x base) :=
  Eqn.ofRows (RowAlgebra.auxiliary_law (x := x) hx)

theorem substitution_law {c b x : Nat} (hc : 0 < c) (hb : 0 < b) (hx : 0 < x) :
    Eqn (substitution ⋆ c ⋆ b ⋆ x) (c ⋆ K x ⋆ (b ⋆ x)) :=
  Eqn.ofRows (RowAlgebra.substitution_law (c := c) (b := b) (x := x) hc hb hx)

theorem final_tester_law {x y : Nat} (hx : 0 < x) (hy : 0 < y) :
    Eqn (tester ⋆ K x ⋆ y) (D y x) :=
  Eqn.ofRows (RowAlgebra.final_tester_law (x := x) (y := y) hx hy)

abbrev Positive := {n : Nat // 0 < n}

def signature : Splitting.Signature Positive :=
  RowAlgebra.signature (s := primitive) (P := PositiveCode) (R := Rel)

def positiveRelation (x y : Positive) : Prop := Eqn x.val y.val

/-- Only on the positive subtype can the raw relation recover both guards. -/
theorem positiveRelation_iff (x y : Positive) : positiveRelation x y ↔ Rel x.val y.val :=
  ⟨fun h => h.relation, fun h => ⟨x.property,y.property,h⟩⟩

theorem positive_congruence : Splitting.Congruence signature positiveRelation where
  refl x := Eqn.refl x.property
  sym := fun {_} {_} h => h.symm
  tr := fun {_} {_} {_} h k => h.trans k
  ap := fun {_} {_} {_} {_} h k => application_congr h k

theorem positive_laws : Splitting.PositiveLaws signature positiveRelation :=
  (RowAlgebra.positive_laws (s := primitive) (P := PositiveCode) (R := Rel)).weaken
    (fun {x y} h => (positiveRelation_iff x y).mpr h)

theorem proper (no_contradiction : ¬Generated 2) : Splitting.Proper positiveRelation := by
  intro all
  apply RowAlgebra.proper (s := primitive) (P := PositiveCode) (R := Rel)
    (show ¬Rel 0 1 from no_contradiction)
  exact fun x y => (positiveRelation_iff x y).mp (all x y)

/-- A finite list of requested equality-or-constant splits can be satisfied by
an enlarged proper congruence while retaining all numerical relation facts. -/
theorem finite_split (no_contradiction : ¬Generated 2) (pairs : List (Positive × Positive)) :
    ∃ U, Splitting.Below positiveRelation U ∧ Splitting.Congruence signature U ∧
      Splitting.PositiveLaws signature U ∧ Splitting.Proper U ∧
      ¬U (Splitting.eye signature) (Splitting.K signature (Splitting.eye signature)) ∧
      ∀ pair ∈ pairs, Splitting.Split signature U pair.1 pair.2 :=
  Splitting.finite_split positive_congruence positive_laws (proper no_contradiction) pairs

end NFCS149.Interpretation.NumericalAlgebra
