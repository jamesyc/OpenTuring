module
public import NF130.Calculus
public import OpenTuring.Calculus.Applicative.NumericTerms
public import OpenTuring.Calculus.Applicative.Selectors

/-! The diagonal witness has code E(I(b,c),I(b,c)). To evaluate that tag we
read the *two numerical children* of its left component. Taking a witness
from the denotation of I(b,c) alone would lose the two arguments. -/
@[expose] public section
namespace NF130.Interpretation.Values
open NF130.Calculus
open OpenTuring.Calculus.Applicative
open OpenTuring.Calculus.Applicative.NumericTerms
open OpenTuring.Calculus.BinaryImplication
open OpenTuring.Encoding.Pairing

variable {V : Type u} (a : Algebra V)

private theorem left_le (n : Nat) : left n ≤ n / 2 := Cantor.unpair_right_le _
private theorem right_le (n : Nat) : right n ≤ n / 2 := Cantor.unpair_left_le _

noncomputable def denote (n : Nat) : V :=
  if n = 0 then a.base
  else if n = 1 then a.point
  else if n % 2 = 0 then a.app (denote (left n)) (denote (right n))
  else if left n = 0 then a.test (denote (right n))
  else a.witness (denote (right (left n))) (denote (left (left n)))
termination_by n
decreasing_by
  all_goals
    have := left_le n
    have := right_le n
    have := left_le (left n)
    have := right_le (left n)
    omega

local notation "v" => denote a

theorem zero : v 0 = a.base := by rw [denote]; simp

theorem value_one : v 1 = a.point := by rw [denote]; simp

theorem application (x y : Nat) : v (I x y) = a.app (v x) (v y) := by
  by_cases z : I x y = 0
  · have hx : x ≤ I x y := atom_left_le _ _
    have hy : y ≤ I x y := atom_right_le _ _
    obtain ⟨rfl,rfl⟩ : x = 0 ∧ y = 0 := by omega
    simpa only [I,atom_zero,zero] using a.base_fixed.symm
  · have h : I x y ≠ 1 := by
      have m : I x y % 2 = 0 := atom_mod _ _
      omega
    rw [denote, ite_eq_right z, ite_eq_right h, ite_eq_left (atom_mod _ _)]
    simp only [I, left_atom, right_atom]

theorem header (c : Nat) (hc : 0 < c) : v (H c) = a.test (v c) := by
  have p := atom_ge_two_of_right_pos 0 hc
  have h : 1 < H c := by change 1 < atom 0 c + 1; omega
  rw [denote, ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [H,E,imp_mod,left_imp,right_imp,ite_false,ite_true,Nat.one_ne_zero]

theorem witness (b c : Nat) (hc : 0 < c) :
    v (E (I b c) (I b c)) = a.witness (v c) (v b) := by
  have p := atom_ge_two_of_right_pos b hc
  have h := imp_left_lt (atom b c) (atom b c)
  unfold E I
  rw [denote, ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [imp_mod, left_imp, right_imp, Nat.one_ne_zero, ite_false,
    show atom b c ≠ 0 by omega, left_atom, right_atom]

/-- Extensionality row: the two testers agree in both equality cases. -/
theorem extensional_row (x b c : Nat) (positive : 0 < c) :
    v (I (I (H (I c (E (I b c) (I b c)))) (I b (E (I b c) (I b c)))) (I x b)) =
      v (I (I (H c) b) (I x c)) := by
  have inner_positive : 0 < I c (E (I b c) (I b c)) :=
    Nat.lt_of_lt_of_le positive (atom_left_le _ _)
  simp only [application a,
    header a _ inner_positive,
    header a _ positive]
  classical
  by_cases values : v c = v b
  · rw [values]
    rw [a.yes, a.yes]
  · have applications : a.app (v c) (v (E (I b c) (I b c))) ≠ a.app (v b) (v (E (I b c) (I b c))) :=
      fun h => values (a.witness_separates _ _ (by rw [witness a b c positive] at h; exact h))
    rw [a.no _ _ applications, a.no _ _ values]

/-- Every row is interpreted using one common assignment to raw numerals. -/
theorem relationLaws :
    RelationLaws (fun x y => v x = v y) where
  seed := rfl
  konst := by
    intro x c hc
    simp only [application a,
      zero a, header a _ hc]
    exact a.retrieve _ _
  tester := by
    intro x b c hc same
    simp only [application a, header a _ hc]
    rw [same]
    exact a.yes _ _
  extensional := extensional_row a
  congruence := by
    intro x y c _ same
    simp only [application a, same]
  composition := by
    intro x b c hc
    simp only [application a, header a _ hc,
      value_one]
    exact a.composition _ _ _
  transitivity := by
    intro x y c _ xy xc
    exact xy.symm.trans xc

include a in
theorem generated_ne_two : ¬ Generated 2 := by
  apply NF130.Calculus.generated_ne_two (relationLaws a)
  intro collapsed
  rw [zero, value_one] at collapsed
  exact a.point_ne_base collapsed.symm

end NF130.Interpretation.Values
