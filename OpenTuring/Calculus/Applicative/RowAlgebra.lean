module
public import OpenTuring.Calculus.Applicative.Splitting

/-! Positive applicative algebras extracted from guarded numerical rows.
This component is independent of arithmetic, any set theory, and the optional
Cantorian row. Its primitive contract is instantiated by actual row derivations
in clients. In particular, replacement of the raw zero argument is proved
separately from positive congruence. -/
@[expose] public section
namespace OpenTuring.Calculus.Applicative.RowAlgebra
universe u

structure Primitive (A : Type u) where
  app : A → A → A
  imp : A → A → A

variable {A : Type u} [Zero A] [One A]
namespace Primitive
variable (s : Primitive A)
def header (x : A) := s.imp 0 x
def constant (x : A) := s.app 0 (s.header x)
def test (x y : A) := s.app (s.header x) y
def lens (x y : A) := s.test (s.app x (s.imp x y)) (s.app y (s.imp x y))
def identity := s.test 1 1
def base := s.app (s.test s.identity s.identity) 0
def composition (c b : A) := s.app (s.app 1 (s.constant c)) b
def auxiliary := s.app (s.app 1 (s.composition 1 s.base)) (s.constant s.base)
def substitution := s.composition 1 s.auxiliary
def tester := s.app 1 s.identity
end Primitive

class OrdinaryRows (s : Primitive A) (Positive : A → Prop) (R : A → A → Prop) : Prop where
  one_positive : Positive 1
  app_left : ∀ x y, Positive x → Positive (s.app x y)
  app_right : ∀ x y, Positive y → Positive (s.app x y)
  imp_positive : ∀ x y, Positive (s.imp x y)
  reflexivity : ∀ x, R x x
  fork : ∀ a b c, Positive c → R a b → R a c → R b c
  apply : ∀ x y z, Positive z → R x y → R (s.app x z) (s.app y z)
  constant : ∀ a c, Positive c → R (s.app (s.constant c) a) c
  tester : ∀ a b c, Positive c → R b c → R (s.app (s.test c b) a) a
  lens : ∀ x y f, Positive x →
    R (s.app (s.lens x y) (s.app f y)) (s.app (s.test x y) (s.app f x))
  composition : ∀ c b x, Positive x →
    R (s.app (s.app (s.app 1 c) b) x) (s.app (s.app c (s.header x)) (s.app b x))

structure Eqn (s : Primitive A) (Positive : A → Prop) (R : A → A → Prop) (x y : A) : Prop where
  positive : Positive x
  right : Positive y
  relation : R x y

variable {s : Primitive A} {P : A → Prop} {R : A → A → Prop} [rows : OrdinaryRows s P R]
include rows
local infixl:70 " ⋆ " => s.app

theorem positive_left (x : A) {y : A} (h : P y) : P (y ⋆ x) := rows.app_left y x h
theorem positive_right (x : A) {y : A} (h : P y) : P (x ⋆ y) := rows.app_right x y h
theorem header_positive (x : A) : P (s.header x) := rows.imp_positive 0 x
theorem constant_positive (x : A) : P (s.constant x) := positive_right (s := s) (P := P) (R := R) 0 (header_positive (s := s) (P := P) (R := R) x)
theorem test_positive (x y : A) : P (s.test x y) := positive_left (s := s) (P := P) (R := R) y (header_positive (s := s) (P := P) (R := R) x)
theorem lens_positive (x y : A) : P (s.lens x y) := test_positive (s := s) (P := P) (R := R) _ _
theorem identity_positive : P s.identity := test_positive (s := s) (P := P) (R := R) _ _
theorem base_positive : P s.base := positive_left (s := s) (P := P) (R := R) 0 (test_positive (s := s) (P := P) (R := R) _ _)

theorem rel_symm {x y : A} (positive : P x) (same : R x y) : R y x :=
  rows.fork x y x positive same (rows.reflexivity x)
theorem rel_trans {x y z : A} (positive : P x) (right : P z) (one : R x y) (two : R y z) : R x z :=
  rows.fork y x z right (rel_symm (s := s) (P := P) (R := R) positive one) two

namespace Eqn
variable {x y z : A}
theorem refl (positive : P x) : Eqn s P R x x := ⟨positive,positive,rows.reflexivity x⟩
theorem symm (same : Eqn s P R x y) : Eqn s P R y x :=
  ⟨same.right,same.positive,rel_symm (s := s) (P := P) (R := R) same.positive same.relation⟩
theorem trans (one : Eqn s P R x y) (two : Eqn s P R y z) : Eqn s P R x z :=
  ⟨one.positive,two.right,rel_trans (s := s) (P := P) (R := R) one.positive two.right one.relation two.relation⟩
theorem apply (same : Eqn s P R x y) {a : A} (positive : P a) : Eqn s P R (x ⋆ a) (y ⋆ a) :=
  ⟨positive_left (s := s) (P := P) (R := R) _ same.positive,positive_left (s := s) (P := P) (R := R) _ same.right,rows.apply x y a positive same.relation⟩
end Eqn

theorem constant_law {x y : A} (hx : P x) (_hy : P y) : Eqn s P R (s.constant x ⋆ y) x :=
  ⟨positive_left (s := s) (P := P) (R := R) _ (constant_positive (s := s) (P := P) (R := R) x),hx,rows.constant y x hx⟩
theorem tester_law {x y u : A} (same : Eqn s P R x y) (hu : P u) : Eqn s P R (s.test y x ⋆ u) u :=
  ⟨positive_left (s := s) (P := P) (R := R) _ (test_positive (s := s) (P := P) (R := R) _ _),hu,rows.tester u x y same.right same.relation⟩
theorem lens_law {x y u : A} (hx : P x) :
    Eqn s P R (s.lens x y ⋆ (u ⋆ y)) (s.test x y ⋆ (u ⋆ x)) :=
  ⟨positive_left (s := s) (P := P) (R := R) _ (lens_positive (s := s) (P := P) (R := R) _ _),positive_left (s := s) (P := P) (R := R) _ (test_positive (s := s) (P := P) (R := R) _ _),rows.lens x y u hx⟩

theorem argument_congr {x y f : A} (same : Eqn s P R x y) (hf : P f) : Eqn s P R (f ⋆ x) (f ⋆ y) := by
  have atWitness := same.apply (rows.imp_positive y x)
  have first := tester_law (s := s) (P := P) (R := R) atWitness (positive_left (s := s) (P := P) (R := R) x hf)
  have second := tester_law (s := s) (P := P) (R := R) same (positive_left (s := s) (P := P) (R := R) y hf)
  exact first.symm.trans ((lens_law (s := s) (P := P) (R := R) (u := f) same.right).trans second)

theorem application_congr {f g x y : A} (fg : Eqn s P R f g) (xy : Eqn s P R x y) :
    Eqn s P R (f ⋆ x) (g ⋆ y) :=
  (fg.apply xy.positive).trans (argument_congr (s := s) (P := P) (R := R) xy fg.right)

theorem identity_law {x : A} (hx : P x) : Eqn s P R (s.identity ⋆ x) x :=
  tester_law (s := s) (P := P) (R := R) (Eqn.refl rows.one_positive) hx

theorem base_rel_zero : R s.base 0 :=
  rows.tester 0 s.identity s.identity (identity_positive (s := s) (P := P) (R := R)) (rows.reflexivity _)
theorem zero_rel_base : R 0 s.base := rel_symm (s := s) (P := P) (R := R) (base_positive (s := s) (P := P) (R := R)) (base_rel_zero (s := s) (P := P) (R := R))

theorem base_retrieves {x : A} (_hx : P x) : Eqn s P R (s.base ⋆ s.header x) (s.constant x) :=
  ⟨positive_left (s := s) (P := P) (R := R) _ (base_positive (s := s) (P := P) (R := R)),constant_positive (s := s) (P := P) (R := R) x,
    rel_symm (s := s) (P := P) (R := R) (positive_right (s := s) (P := P) (R := R) 0 (header_positive (s := s) (P := P) (R := R) x)) (rows.apply 0 s.base _ (header_positive (s := s) (P := P) (R := R) x) (zero_rel_base (s := s) (P := P) (R := R)))⟩

theorem argument_zero {f : A} (hf : P f) : Eqn s P R (f ⋆ 0) (f ⋆ s.base) := by
  have atWitness := rows.apply 0 s.base (s.imp s.base 0) (rows.imp_positive _ _) (zero_rel_base (s := s) (P := P) (R := R))
  have first : Eqn s P R (s.lens s.base 0 ⋆ (f ⋆ 0)) (f ⋆ 0) :=
    ⟨positive_left (s := s) (P := P) (R := R) _ (lens_positive (s := s) (P := P) (R := R) _ _),positive_left (s := s) (P := P) (R := R) _ hf,
      rows.tester _ _ _ (positive_left (s := s) (P := P) (R := R) _ (base_positive (s := s) (P := P) (R := R))) atWitness⟩
  have last : Eqn s P R (s.test s.base 0 ⋆ (f ⋆ s.base)) (f ⋆ s.base) :=
    ⟨positive_left (s := s) (P := P) (R := R) _ (test_positive (s := s) (P := P) (R := R) _ _),positive_left (s := s) (P := P) (R := R) _ hf,
      rows.tester _ _ _ (base_positive (s := s) (P := P) (R := R)) (zero_rel_base (s := s) (P := P) (R := R))⟩
  exact first.symm.trans ((lens_law (s := s) (P := P) (R := R) (u := f) (base_positive (s := s) (P := P) (R := R))).trans last)

theorem composition_positive (c b : A) : P (s.composition c b) :=
  positive_left (s := s) (P := P) (R := R) _ (positive_left (s := s) (P := P) (R := R) _ rows.one_positive)
theorem auxiliary_positive : P s.auxiliary := positive_left (s := s) (P := P) (R := R) _ (positive_left (s := s) (P := P) (R := R) _ rows.one_positive)
theorem substitution_positive : P s.substitution := composition_positive (s := s) (P := P) (R := R) _ _
theorem final_tester_positive : P s.tester := positive_left (s := s) (P := P) (R := R) _ rows.one_positive

theorem primitive_composition {x c : A} (hx : P x) (hc : P c) (b : A) :
    Eqn s P R (1 ⋆ c ⋆ b ⋆ x) (c ⋆ s.header x ⋆ (b ⋆ x)) :=
  ⟨positive_left (s := s) (P := P) (R := R) _ (positive_left (s := s) (P := P) (R := R) _ (positive_left (s := s) (P := P) (R := R) _ rows.one_positive)),
    positive_left (s := s) (P := P) (R := R) _ (positive_left (s := s) (P := P) (R := R) _ hc),rows.composition c b x hx⟩

theorem composition_law {c x : A} (hc : P c) (hx : P x) (b : A) :
    Eqn s P R (s.composition c b ⋆ x) (c ⋆ (b ⋆ x)) :=
  (primitive_composition (s := s) (P := P) (R := R) hx (constant_positive (s := s) (P := P) (R := R) c) b).trans
    ((constant_law (s := s) (P := P) (R := R) hc (header_positive (s := s) (P := P) (R := R) x)).apply (positive_right (s := s) (P := P) (R := R) b hx))

theorem auxiliary_law {x : A} (hx : P x) : Eqn s P R (s.auxiliary ⋆ x) (s.composition x s.base) := by
  have first := primitive_composition (s := s) (P := P) (R := R) hx (composition_positive (s := s) (P := P) (R := R) 1 s.base) (s.constant s.base)
  have second := (composition_law (s := s) (P := P) (R := R) rows.one_positive (header_positive (s := s) (P := P) (R := R) x) s.base).apply
    (positive_right (s := s) (P := P) (R := R) (s.constant s.base) hx)
  have third := (argument_congr (s := s) (P := P) (R := R) (base_retrieves (s := s) (P := P) (R := R) hx) rows.one_positive).apply
    (positive_right (s := s) (P := P) (R := R) (s.constant s.base) hx)
  have fourth := argument_congr (s := s) (P := P) (R := R) (constant_law (s := s) (P := P) (R := R) (base_positive (s := s) (P := P) (R := R)) hx)
    (positive_left (s := s) (P := P) (R := R) (s.constant x) rows.one_positive)
  exact first.trans (second.trans (third.trans fourth))

theorem substitution_law {c b x : A} (hc : P c) (hb : P b) (hx : P x) :
    Eqn s P R (s.substitution ⋆ c ⋆ b ⋆ x) (c ⋆ s.constant x ⋆ (b ⋆ x)) := by
  have first := ((composition_law (s := s) (P := P) (R := R) rows.one_positive hc s.auxiliary).apply hb).apply hx
  have second := ((argument_congr (s := s) (P := P) (R := R) (auxiliary_law (s := s) (P := P) (R := R) hc) rows.one_positive).apply hb).apply hx
  have third := primitive_composition (s := s) (P := P) (R := R) hx (composition_positive (s := s) (P := P) (R := R) c s.base) b
  have fourth := (composition_law (s := s) (P := P) (R := R) hc (header_positive (s := s) (P := P) (R := R) x) s.base).apply (positive_right (s := s) (P := P) (R := R) b hx)
  have fifth := (argument_congr (s := s) (P := P) (R := R) (base_retrieves (s := s) (P := P) (R := R) hx) hc).apply (positive_right (s := s) (P := P) (R := R) b hx)
  exact first.trans (second.trans (third.trans (fourth.trans fifth)))

theorem final_tester_law {x y : A} (hx : P x) (hy : P y) :
    Eqn s P R (s.tester ⋆ s.constant x ⋆ y) (s.test y x) := by
  have first := primitive_composition (s := s) (P := P) (R := R) hy ((identity_positive (s := s) (P := P) (R := R))) (s.constant x)
  have second := (identity_law (s := s) (P := P) (R := R) (header_positive (s := s) (P := P) (R := R) y)).apply (positive_right (s := s) (P := P) (R := R) (s.constant x) hy)
  have third := argument_congr (s := s) (P := P) (R := R) (constant_law (s := s) (P := P) (R := R) hx hy) (header_positive (s := s) (P := P) (R := R) y)
  exact first.trans (second.trans third)

abbrev Positive (P : A → Prop) := {x : A // P x}

def signature : Splitting.Signature (Positive P) where
  tester := ⟨s.tester,(final_tester_positive (s := s) (P := P) (R := R))⟩
  constant x := ⟨s.constant x.val,constant_positive (s := s) (P := P) (R := R) x.val⟩
  substitution := ⟨s.substitution,(substitution_positive (s := s) (P := P) (R := R))⟩
  app x y := ⟨s.app x.val y.val,positive_left (s := s) (P := P) (R := R) y.val x.property⟩
  argument x y := ⟨s.imp x.val y.val,rows.imp_positive _ _⟩

def positiveRelation (x y : Positive P) : Prop := R x.val y.val

theorem positive_congruence : Splitting.Congruence (signature (s := s) (P := P) (R := R))
    (positiveRelation (P := P) (R := R)) where
  refl x := rows.reflexivity x.val
  sym {x y} h := rel_symm (s := s) (P := P) (R := R) x.property h
  tr {x y z} h k := rel_trans (s := s) (P := P) (R := R) x.property z.property h k
  ap {x y u v} h k := (application_congr (s := s) (P := P) (R := R) ⟨x.property,y.property,h⟩ ⟨u.property,v.property,k⟩).relation

theorem positive_laws : Splitting.PositiveLaws (signature (s := s) (P := P) (R := R))
    (positiveRelation (P := P) (R := R)) where
  k x y := (constant_law (s := s) (P := P) (R := R) x.property y.property).relation
  b x u v := (substitution_law (s := s) (P := P) (R := R) u.property v.property x.property).relation
  diag x u := (((final_tester_law (s := s) (P := P) (R := R) x.property x.property).apply u.property).trans
    (tester_law (s := s) (P := P) (R := R) (Eqn.refl x.property) u.property)).relation
  lens x y u := by
    have first := (final_tester_law (s := s) (P := P) (R := R)
      (positive_left (s := s) (P := P) (R := R) (s.imp y.val x.val) x.property) (positive_left (s := s) (P := P) (R := R) (s.imp y.val x.val) y.property)).apply
      (positive_right (s := s) (P := P) (R := R) u.val x.property)
    have middle := lens_law (s := s) (P := P) (R := R) (x := y.val) (y := x.val) (u := u.val) y.property
    have last := ((final_tester_law (s := s) (P := P) (R := R) x.property y.property).apply
      (positive_right (s := s) (P := P) (R := R) u.val y.property)).symm
    exact (first.trans (middle.trans last)).relation

theorem proper (separated : ¬R 0 1) : Splitting.Proper (positiveRelation (P := P) (R := R)) := by
  intro all
  exact separated (rows.fork s.base 0 1 rows.one_positive ((base_rel_zero (s := s) (P := P) (R := R)))
    (all ⟨s.base,(base_positive (s := s) (P := P) (R := R))⟩ ⟨1,rows.one_positive⟩))

theorem header_congr {x y : A} (same : Eqn s P R x y) : Eqn s P R (s.header x) (s.header y) := by
  have reflected : R (s.header x) (s.header y) := by
    apply Splitting.witness_reflects (x := ⟨s.header x,header_positive (s := s) (P := P) (R := R) x⟩)
      (y := ⟨s.header y,header_positive (s := s) (P := P) (R := R) y⟩)
      (positive_congruence (s := s) (P := P) (R := R)) (positive_laws (s := s) (P := P) (R := R))
    have first := (final_tester_law (s := s) (P := P) (R := R) (rows.imp_positive (s.header y) (s.header x)) same.positive).symm
    have middle := argument_congr (s := s) (P := P) (R := R) same
      (positive_left (s := s) (P := P) (R := R) (s.constant (s.imp (s.header y) (s.header x))) ((final_tester_positive (s := s) (P := P) (R := R))))
    have last := final_tester_law (s := s) (P := P) (R := R) (rows.imp_positive (s.header y) (s.header x)) same.right
    exact (first.trans (middle.trans last)).relation
  exact ⟨header_positive (s := s) (P := P) (R := R) x,header_positive (s := s) (P := P) (R := R) y,reflected⟩

theorem Eqn.zero_to_base {f g : A} (same : Eqn s P R f g) : Eqn s P R (f ⋆ 0) (g ⋆ s.base) :=
  (argument_zero (s := s) (P := P) (R := R) same.positive).trans (same.apply (base_positive (s := s) (P := P) (R := R)))

end OpenTuring.Calculus.Applicative.RowAlgebra
