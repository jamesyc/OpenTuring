module
public import OpenTuring.Arithmetic.Model.PA.Division
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Sub.Basic
public import Mathlib.Tactic.Ring

/-! An ordered semiring view of an arbitrary model of the bounded PA
syntax. Operations and order are exactly the existing model operations.
A nominal carrier prevents algebraic instances from changing the instance
search on a client's original carrier. No induction over external predicates
is added by this view. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Model
open _root_.FirstOrder _root_.FirstOrder.Language

@[ext] structure OrderedCarrier (A : Type u) where
  raw : A

namespace OrderedCarrier
variable {A : Type u}

theorem eq_of_raw_eq {x y : OrderedCarrier A} (h : x.raw = y.raw) : x = y := by
  cases x
  cases y
  cases h
  rfl

variable [L_arith.Structure A]

instance : Zero (OrderedCarrier A) := ⟨⟨zeroA A⟩⟩
instance : One (OrderedCarrier A) := ⟨⟨ofNatA A 1⟩⟩
instance : Add (OrderedCarrier A) := ⟨fun x y => ⟨addA A x.raw y.raw⟩⟩
instance : Mul (OrderedCarrier A) := ⟨fun x y => ⟨mulA A x.raw y.raw⟩⟩
instance : LE (OrderedCarrier A) := ⟨fun x y => leA A x.raw y.raw⟩
instance : LT (OrderedCarrier A) := ⟨fun x y => ltA A x.raw y.raw⟩
noncomputable instance : Sub (OrderedCarrier A) := ⟨fun x y => ⟨subA A x.raw y.raw⟩⟩

variable [Fact (A ⊨ PA)]
theorem model : A ⊨ PA := Fact.out

instance : CommSemiring (OrderedCarrier A) where
  add := (· + ·)
  zero := 0
  add_assoc x y z := eq_of_raw_eq (pa_add_assoc model x.raw y.raw z.raw)
  zero_add x := eq_of_raw_eq (pa_zero_add model x.raw)
  add_zero x := eq_of_raw_eq ((basicLaws_of_model model).add_zero x.raw)
  add_comm x y := eq_of_raw_eq (pa_add_comm model x.raw y.raw)
  nsmul := nsmulRec
  mul := (· * ·)
  mul_assoc x y z := eq_of_raw_eq (pa_mul_assoc model x.raw y.raw z.raw)
  one := 1
  one_mul x := eq_of_raw_eq (by
    change mulA A (succA A (zeroA A)) x.raw = x.raw
    rw [pa_succ_mul model,pa_zero_mul model,pa_zero_add model])
  mul_one x := eq_of_raw_eq (by
    change mulA A x.raw (succA A (zeroA A)) = x.raw
    rw [(basicLaws_of_model model).mul_succ,(basicLaws_of_model model).mul_zero,pa_zero_add model])
  left_distrib x y z := eq_of_raw_eq (pa_mul_add model x.raw y.raw z.raw)
  right_distrib x y z := eq_of_raw_eq (pa_add_mul model x.raw y.raw z.raw)
  zero_mul x := eq_of_raw_eq (pa_zero_mul model x.raw)
  mul_zero x := eq_of_raw_eq ((basicLaws_of_model model).mul_zero x.raw)
  mul_comm x y := eq_of_raw_eq (pa_mul_comm model x.raw y.raw)
  npow := npowRec
  natCast n := ⟨ofNatA A n⟩
  natCast_zero := rfl
  natCast_succ n := eq_of_raw_eq (by
    change succA A (ofNatA A n) = addA A (ofNatA A n) (succA A (zeroA A))
    rw [(basicLaws_of_model model).add_succ,(basicLaws_of_model model).add_zero])

omit [Fact (A ⊨ PA)] in
@[simp] theorem raw_zero : (0 : OrderedCarrier A).raw = zeroA A := rfl
omit [Fact (A ⊨ PA)] in
@[simp] theorem raw_one : (1 : OrderedCarrier A).raw = ofNatA A 1 := rfl
@[simp] theorem raw_nat (n : Nat) : (n : OrderedCarrier A).raw = ofNatA A n := rfl
omit [Fact (A ⊨ PA)] in
@[simp] theorem raw_add (x y : OrderedCarrier A) : (x+y).raw = addA A x.raw y.raw := rfl
omit [Fact (A ⊨ PA)] in
@[simp] theorem raw_mul (x y : OrderedCarrier A) : (x*y).raw = mulA A x.raw y.raw := rfl
omit [Fact (A ⊨ PA)] in
@[simp] theorem raw_sub (x y : OrderedCarrier A) : (x-y).raw = subA A x.raw y.raw := rfl

theorem raw_succ (x : OrderedCarrier A) : (x+1).raw = succA A x.raw := by
  change addA A x.raw (succA A (zeroA A)) = succA A x.raw
  rw [(basicLaws_of_model model).add_succ,(basicLaws_of_model model).add_zero]

noncomputable instance : LinearOrder (OrderedCarrier A) where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl x := pa_le_refl model x.raw
  le_trans _ _ _ := pa_le_trans model
  le_antisymm _ _ h k := eq_of_raw_eq (pa_le_antisymm model h k)
  le_total x y := pa_le_total model x.raw y.raw
  lt_iff_le_not_ge x y := (pa_lt_iff_le_and_ne model).trans (by
    constructor
    · rintro ⟨le,ne⟩
      exact ⟨le,fun reverse => ne (pa_le_antisymm model le reverse)⟩
    · rintro ⟨le,reverse⟩
      refine ⟨le,fun same => reverse ?_⟩
      change leA A y.raw x.raw
      rw [←same]
      exact pa_le_refl model x.raw)
  toDecidableLE := Classical.decRel _
  toDecidableLT := Classical.decRel _
  toDecidableEq := Classical.decEq _

omit [Fact (A ⊨ PA)] in
theorem le_iff (x y : OrderedCarrier A) : x ≤ y ↔ leA A x.raw y.raw := Iff.rfl
omit [Fact (A ⊨ PA)] in
theorem lt_iff (x y : OrderedCarrier A) : x < y ↔ ltA A x.raw y.raw := Iff.rfl

instance : CanonicallyOrderedAdd (OrderedCarrier A) where
  exists_add_of_le {x y} h := by
    obtain ⟨z,sum⟩ := h
    exact ⟨⟨z⟩,eq_of_raw_eq sum.symm⟩
  le_add_self x y := ⟨y.raw,pa_add_comm model _ _⟩
  le_self_add x y := ⟨y.raw,rfl⟩

instance : IsOrderedCancelAddMonoid (OrderedCarrier A) where
  add_le_add_left x y h z := by
    obtain ⟨d,sum⟩ := h
    refine ⟨d,?_⟩
    change addA A (addA A x.raw z.raw) d = addA A y.raw z.raw
    rw [pa_add_assoc model,pa_add_comm model z.raw d,←pa_add_assoc model,sum]
  le_of_add_le_add_left x y z h := by
    obtain ⟨d,sum⟩ := h
    refine ⟨d,?_⟩
    change addA A (addA A x.raw y.raw) d = addA A x.raw z.raw at sum
    rw [pa_add_assoc model] at sum
    exact pa_add_left_cancel model sum

theorem lt_iff_exists_add_one (x y : OrderedCarrier A) :
    x < y ↔ ∃d, y = x+d+1 := by
  constructor
  · rintro ⟨d,sum⟩
    refine ⟨⟨d⟩,eq_of_raw_eq ?_⟩
    rw [raw_succ]
    exact ((basicLaws_of_model model).add_succ x.raw d).symm.trans sum |>.symm
  · rintro ⟨d,rfl⟩
    exact ⟨d.raw,by rw [raw_succ]; exact (basicLaws_of_model model).add_succ _ _⟩

theorem add_one_le_iff (x y : OrderedCarrier A) : x+1 ≤ y ↔ x < y := by
  constructor
  · intro h
    obtain ⟨d,hd⟩ := exists_add_of_le h
    apply (lt_iff_exists_add_one x y).mpr
    exact ⟨d,by simpa only [add_assoc,add_comm,add_left_comm] using hd⟩
  · intro h
    obtain ⟨d,rfl⟩ := (lt_iff_exists_add_one x y).mp h
    simpa only [add_assoc,add_comm,add_left_comm] using
      (show x+1 ≤ (x+1)+d from le_self_add)

instance : IsStrictOrderedRing (OrderedCarrier A) where
  zero_le_one := pa_zero_le model _
  exists_pair_ne := ⟨0,1,fun same =>
    (basicLaws_of_model model).succ_ne_zero (zeroA A) (congrArg raw same).symm⟩
  mul_lt_mul_of_pos_left a ha b c hbc := by
    obtain ⟨d,hd⟩ := (lt_iff_exists_add_one 0 a).mp ha
    obtain ⟨e,he⟩ := (lt_iff_exists_add_one b c).mp hbc
    apply (lt_iff_exists_add_one (a*b) (a*c)).mpr
    refine ⟨a*e+d,?_⟩
    rw [he,hd]
    ring
  mul_lt_mul_of_pos_right a ha b c hbc := by
    obtain ⟨d,hd⟩ := (lt_iff_exists_add_one 0 a).mp ha
    obtain ⟨e,he⟩ := (lt_iff_exists_add_one b c).mp hbc
    apply (lt_iff_exists_add_one (b*a) (c*a)).mpr
    refine ⟨a*e+d,?_⟩
    rw [he,hd]
    ring

omit [Fact (A ⊨ PA)] in
theorem add_sub_of_le {x y : OrderedCarrier A} (h : y ≤ x) : y+(x-y)=x :=
  eq_of_raw_eq (pa_add_sub_of_le h)

omit [Fact (A ⊨ PA)] in
theorem sub_eq_zero_of_not_le {x y : OrderedCarrier A} (h : ¬y ≤ x) : x-y=0 := by
  apply eq_of_raw_eq
  change subA A x.raw y.raw = zeroA A
  exact dite_eq_right h

noncomputable instance : OrderedSub (OrderedCarrier A) where
  tsub_le_iff_right x y z := by
    by_cases h : y ≤ x
    · have same := add_sub_of_le h
      constructor
      · intro bound
        calc x = y+(x-y) := same.symm
             _ ≤ y+z := by simpa only [add_comm] using add_le_add_left bound y
             _ = z+y := add_comm y z
      · intro bound
        apply le_of_add_le_add_left (a := y)
        rw [same,add_comm y z]
        exact bound
    · rw [sub_eq_zero_of_not_le h]
      exact ⟨fun _ => le_trans (le_of_not_ge h) (le_add_self),fun _ => zero_le⟩

end OrderedCarrier
end OpenTuring.Arithmetic.Model
