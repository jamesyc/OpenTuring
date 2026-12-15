module
public import OpenTuring.SetTheory.Applicative.BooleanMembership
public import OpenTuring.Calculus.Applicative.Readback
public import OpenTuring.SetTheory.Cantorian.Basic

/-! The raw header's equality test and its separation from double singleton
sets. These facts use the truth value's proved identity action and the split
algebra law; they do not identify arbitrary applicative objects with sets.
-/
@[expose] public section

namespace OpenTuring.SetTheory.Applicative.BooleanMembership
open OpenTuring.Calculus.Applicative
open OpenTuring.Calculus.Applicative.Splitting
open OpenTuring.Calculus.Applicative.Stratified
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Cantorian

variable {A : Type u} {s : Signature A}
variable (ctx : BooleanContext s) (total : Total s)
variable (truth_identity : ∀x, s.app ctx.tester.truth x = x)
include ctx total truth_identity

/-- In the calibrated split algebra the raw tester is truth exactly at equality. -/
theorem raw_tester_truth (x y : A) : T s x y = ctx.tester.truth ↔ x = y := by
  constructor
  · intro same
    rcases total x y with equal | constant
    · exact equal
    · have bad := constant ctx.tester.truth ctx.tester.falsity
      change s.app (T s x y) ctx.tester.truth = s.app (T s x y) ctx.tester.falsity at bad
      rw [same,truth_identity,truth_identity] at bad
      exact False.elim (ctx.tester.different bad)
  · rintro rfl
    apply Splitting.extensional ctx.laws
    intro z
    rw [ctx.laws.diag,truth_identity]

theorem header_truth (x y : A) : s.app (header s x) y = ctx.tester.truth ↔ y = x := by
  rw [header_apply s ctx.laws]
  exact raw_tester_truth ctx total truth_identity y x

omit total truth_identity in
/-- There is an object outside any proposed singleton's sole member. -/
theorem another (x : A) : ∃y, y ≠ x := by
  classical
  by_cases same : ctx.tester.truth = x
  · exact ⟨ctx.tester.falsity,fun bad => ctx.tester.different (same.trans bad.symm)⟩
  · exact ⟨ctx.tester.truth,same⟩

omit total truth_identity in
/-- A constant applicative function cannot be a membership singleton. -/
theorem constant_not_singleton (value member : A) :
    ¬Pair (Membership ctx) member member (K s value) := by
  intro spec
  have first := (spec member).mpr (.inl rfl)
  obtain ⟨other,different⟩ := another ctx member
  have second : Membership ctx other (K s value) :=
    ⟨first.1,(ctx.laws.k value other).trans ((ctx.laws.k value member).symm.trans first.2)⟩
  exact ((spec other).mp second).elim different different

/-- Headers of double constant functions lie outside every double singleton
image. The proof uses the actual internal singleton-image specifications. -/
theorem header_double_constant_outside {source image twice : A}
    (once : SingletonImage (Membership ctx) source image)
    (double : SingletonImage (Membership ctx) image twice) (b : A) :
    ¬Membership ctx (header s (K s (K s b))) twice := by
  intro member
  obtain ⟨one,inImage,headerSingle⟩ := (double _).mp member
  have tested := ((headerSingle one).mpr (.inl rfl)).2
  have same : one = K s (K s b) := (header_truth ctx total truth_identity _ _).mp tested
  obtain ⟨x,_,single⟩ := (once one).mp inImage
  rw [same] at single
  exact constant_not_singleton ctx (K s b) x single

end OpenTuring.SetTheory.Applicative.BooleanMembership
