module
public import NF130.Calculus
public import OpenTuring.Calculus.Applicative.RowAlgebra
public import OpenTuring.Calculus.Applicative.CountableSplitting
public import OpenTuring.Calculus.Applicative.SplittingQuotient
public import OpenTuring.Calculus.Applicative.BooleanTester
public import OpenTuring.Encoding.Pairing.Cantor.Positive

/-! Recover the ordinary applicative algebra despite the missing rank-zero
transitivity instruction. The proof does not add that row to the calculus. -/

@[expose] public section
namespace NF130.Interpretation
open NF130.Calculus
open OpenTuring.Calculus.BinaryImplication
open OpenTuring.Calculus.Applicative
open OpenTuring.Encoding.Pairing

namespace Numerical
local infixl:70 " ⋆ " => I

def Rel (x y : Nat) := Generated (I x y)
abbrev Pos (x : Nat) := 0 < x

private theorem left {x : Nat} (hx : Pos x) (y : Nat) : Pos (x ⋆ y) :=
  Nat.lt_of_lt_of_le hx (atom_left_le x y)

private theorem right (x : Nat) {y : Nat} (hy : Pos y) : Pos (x ⋆ y) :=
  Nat.lt_of_lt_of_le hy (atom_right_le x y)

private theorem forkPos {a b c : Nat} (ha : Pos a) (hc : Pos c)
    (ab : Rel a b) (ac : Rel a c) : Rel b c := by
  have rule := generated_row .transitivity a b c ⟨hc,fun _ => ha⟩
  rw [value_transitivity] at rule
  exact generated_mp (generated_mp rule ab) ac

private theorem konst (a : Nat) {c : Nat} (hc : Pos c) : Rel (0 ⋆ H c ⋆ a) c := by
  have rule := generated_row .konst a 0 c ⟨hc,by simp⟩
  rw [value_konst] at rule
  exact rule

private theorem refl (x : Nat) : Rel x x := by
  rcases Nat.eq_zero_or_pos x with rfl|hx
  · exact generated_zero
  · exact forkPos (left (right 0 (imp_pos 0 x)) 0) hx (konst 0 hx) (konst 0 hx)

private theorem tester (a : Nat) {b c : Nat} (hc : Pos c) (bc : Rel b c) :
    Rel (H c ⋆ b ⋆ a) a := by
  have rule := generated_row .tester a b c ⟨hc,by simp⟩
  rw [value_tester] at rule
  exact generated_mp rule bc

private theorem congr {a b c : Nat} (hc : Pos c) (ab : Rel a b) :
    Rel (a ⋆ c) (b ⋆ c) := by
  have rule := generated_row .congruence a b c ⟨hc,by simp⟩
  rw [value_congruence] at rule
  exact generated_mp rule ab

/-- The abstraction's second operation serves only two roles: the header
at zero and the separating argument at positive input. Logical detachment
still uses E, not this operation. -/
def ops : RowAlgebra.Primitive Nat :=
  ⟨I,fun x y => if x = 0 then H y else E (I y x) (I y x)⟩

private theorem lens (x y f : Nat) (hx : Pos x) :
    Rel (ops.lens x y ⋆ (f ⋆ y)) (H x ⋆ y ⋆ (f ⋆ x)) := by
  have rule := generated_row .extensional f y x ⟨hx,by simp⟩
  rw [value_extensional] at rule
  simpa only [RowAlgebra.Primitive.lens, RowAlgebra.Primitive.test,
    RowAlgebra.Primitive.header, ops, ite_eq_right (Nat.ne_of_gt hx), ite_true, Rel] using rule

private def i := H 1 ⋆ 1
private theorem hi : Pos i := left (imp_pos 0 1) 1

/-- Lift every fact 0 ~ c to a fact with the same *positive* left side i⋆0.
At c>0 the lens compares i⋆0 and i⋆c; both testers act as identity. -/
private theorem liftZero {c : Nat} (h : Rel 0 c) : Rel (i ⋆ 0) c := by
  rcases Nat.eq_zero_or_pos c with rfl|hc
  · exact tester 0 (by decide : Pos 1) (refl 1)
  let w := E (I 0 c) (I 0 c)
  have hw : Pos w := imp_pos _ _
  have mid := lens c 0 i hc
  have a := tester (i ⋆ 0) (left hc w) (congr hw h)
  have b := tester (i ⋆ c) hc h
  have d : Rel (i ⋆ c) c := tester c (by decide : Pos 1) (refl 1)
  have hp : Pos (H c ⋆ 0 ⋆ (i ⋆ c)) := left (left (imp_pos 0 c) 0) _
  have hp' : Pos (ops.lens c 0 ⋆ (i ⋆ 0)) := right _ (left hi 0)
  have a' : Rel (ops.lens c 0 ⋆ (i ⋆ 0)) (i ⋆ 0) := by
    simpa only [RowAlgebra.Primitive.lens, RowAlgebra.Primitive.test,
      RowAlgebra.Primitive.header, ops, ite_eq_right (Nat.ne_of_gt hc), ite_true, w] using a
  have e := forkPos hp' hp a' mid
  have f := forkPos (left hi 0) (left hi 0) e (refl _)
  have g := forkPos hp (left hi c) f b
  exact forkPos (left hi c) hc (forkPos (left hi 0) (left hi 0) g (refl _)) d

theorem fork {a b c : Nat} (hc : Pos c) (ab : Rel a b) (ac : Rel a c) : Rel b c := by
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · exact forkPos (left hi 0) hc (liftZero ab) (liftZero ac)
  · exact forkPos ha hc ab ac

instance rows : RowAlgebra.OrdinaryRows ops Pos Rel where
  one_positive := by decide
  app_left _ y h := left h y
  app_right x _ h := right x h
  imp_positive x y := by
    change Pos (if x = 0 then H y else E (I y x) (I y x))
    split <;> exact imp_pos _ _
  reflexivity := refl
  fork _ _ _ := fork
  apply _ _ _ := congr
  constant a _ := konst a
  tester a _ _ := tester a
  lens := lens
  composition c b x hx := by
    have rule := generated_row .composition b c x ⟨hx,by simp⟩
    rw [value_composition] at rule
    exact rule
end Numerical

open Numerical

/-- A non-alarming six-row calculus supplies an extensional applicative
basis with a two-valued fixed-point tester. This is not by itself a model
of pure NF: a membership interpretation still has to be supplied. -/
theorem split_basis_of_not_generated (no : ¬Generated 2) :
    ∃ (A : Type) (s : Splitting.Signature A),
      Splitting.PositiveLaws s Eq ∧ Splitting.Total s ∧
      Splitting.eye s ≠ Splitting.K s (Splitting.eye s) ∧
      (∀ f g, (∀ x, s.app f x = s.app g x) → f = g) ∧
      Nonempty (BooleanTester s.app) := by
  obtain ⟨_,_,c,e,_,sep,split⟩ := Splitting.countable_split
    (RowAlgebra.positive_congruence (s := ops) (P := Pos) (R := Rel))
    (RowAlgebra.positive_laws (s := ops) (P := Pos) (R := Rel))
    (RowAlgebra.proper (s := ops) (P := Pos) (R := Rel) no)
    Cantor.positivePair Cantor.positivePair_covers
  have laws := c.pass e
  have total := c.split e split
  have ne := c.nontrivial e sep
  exact ⟨c.Space, c.model e, laws, total, ne, fun _ _ => Splitting.extensional laws,
    BooleanTester.exists_of_split laws total _ _ ne⟩

end NF130.Interpretation
