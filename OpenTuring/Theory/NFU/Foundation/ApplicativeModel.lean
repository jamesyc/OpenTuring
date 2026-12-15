module
public import OpenTuring.Theory.NFU.Foundation.ApplicativeSyntax
public import OpenTuring.Calculus.Applicative.FirstOrder.CoreModels
public import OpenTuring.Calculus.Applicative.SplittingQuotient
public import OpenTuring.Theory.NFU.Foundation.Theory
public import OpenTuring.Theory.NFU.Foundation.Infinity
public import OpenTuring.Theory.NFU.Infinity

/-! The fixed Boolean formulas interpret NFU with Infinity in every model
of the finite applicative core. The source carrier is the actual congruence
quotient. This file has no Cantorian-set assumption or readback equation. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.Applicative
open FFL FFL.FirstOrder
open OpenTuring.Calculus.Applicative
open OpenTuring.Calculus.Applicative.Stratified
open OpenTuring.SetTheory.Applicative.BooleanMembership

variable {A : Type u} {s : Calculus.Applicative.FirstOrder.Operations A} {R : A → A → Prop}

namespace Core
variable (core : Calculus.Applicative.FirstOrder.CoreHolds s R)

abbrev congruence : Splitting.Congruence s.toSignature R := core.1
abbrev laws : Splitting.PositiveLaws s.toSignature R := core.2.1
abbrev Space := core.1.Space
noncomputable abbrev signature : Splitting.Signature (Space core) := core.1.model core.2.1

noncomputable def tester : BooleanTester (signature core).app :=
  Classical.choose (BooleanTester.exists_of_split_with_values
    (core.1.pass core.2.1) (core.1.split core.2.1 core.2.2.2)
    (Splitting.eye (signature core)) (Splitting.K (signature core) (Splitting.eye (signature core)))
    (core.1.nontrivial core.2.1 core.2.2.1))

theorem tester_spec :
    (tester core).truth = BooleanTester.splitTruth (signature core) (Splitting.eye (signature core)) ∧
      (tester core).falsity = BooleanTester.splitFalsity (signature core) (Splitting.eye (signature core))
        (Splitting.K (signature core) (Splitting.eye (signature core))) ∧
      ∀ x, (signature core).app (tester core).truth x = x :=
  Classical.choose_spec (BooleanTester.exists_of_split_with_values
    (core.1.pass core.2.1) (core.1.split core.2.1 core.2.2.2)
    (Splitting.eye (signature core)) (Splitting.K (signature core) (Splitting.eye (signature core)))
    (core.1.nontrivial core.2.1 core.2.2.1))

noncomputable def context : BooleanContext (signature core) :=
  BooleanContext.ofTester (tester core) (core.1.pass core.2.1)

theorem truth_identity : ∀ x, (signature core).app (context core).tester.truth x = x :=
  (tester_spec core).2.2

theorem truth_image :
    core.1.inj (BooleanTester.splitTruth s.toSignature (Splitting.eye s.toSignature)) =
      (context core).tester.truth := by
  change _ = (tester core).truth
  rw [(tester_spec core).1]
  rfl

theorem falsity_image :
    core.1.inj (BooleanTester.splitFalsity s.toSignature (Splitting.eye s.toSignature)
      (Splitting.K s.toSignature (Splitting.eye s.toSignature))) = (context core).tester.falsity := by
  change _ = (tester core).falsity
  rw [(tester_spec core).2.1]
  rfl

theorem related_iff {x y : A} : R x y ↔ core.1.inj x = core.1.inj y :=
  ⟨core.1.image,fun same => Quotient.exact same⟩

theorem set_iff (f : A) : RawSet s R f ↔ IsSet (context core) (core.1.inj f) := by
  constructor
  · intro raw x
    refine Quotient.inductionOn x ?_
    intro x
    rcases raw x with yes | no
    · exact .inl ((core.1.image yes).trans (truth_image core))
    · exact .inr ((core.1.image no).trans (falsity_image core))
  · intro set x
    rcases set (core.1.inj x) with yes | no
    · exact .inl (Quotient.exact (yes.trans (truth_image core).symm))
    · exact .inr (Quotient.exact (no.trans (falsity_image core).symm))

def semantics : interpretation.Semantics
    (Foundation.structureOf (IsSet (context core)) (Membership (context core)))
    (Calculus.Applicative.FirstOrder.structureOf s R) where
  map := core.1.inj
  surjective := core.1.representative
  function {_} symbol _ := Empty.elim symbol
  relation {_} symbol env := by
    let := Calculus.Applicative.FirstOrder.structureOf s R
    cases symbol with
    | equal => exact related_iff core
    | set => exact (setBody_value s R env).trans (set_iff core (env 0))
    | member =>
      change (A ⊧/env memberBody) ↔ Membership (context core) (core.1.inj (env 0)) (core.1.inj (env 1))
      rw [memberBody_value s R]
      apply and_congr (set_iff core (env 1))
      rw [related_iff core,truth_image core]
      rfl

instance space_nonempty : Nonempty (Space core) := ⟨core.1.inj s.tester⟩

theorem models_infinity :
    letI := Foundation.structureOf (IsSet (context core)) (Membership (context core))
    (Space core)↓[language] ⊧* withInfinity theory := by
  let := Foundation.structureOf (IsSet (context core)) (Membership (context core))
  apply (models_withInfinity_iff theory).mpr
  exact ⟨models_theory_iff.mpr (NFU.applicative_model (context core)),NFU.applicative_infinity (context core)⟩

end Core
end OpenTuring.Theory.NFU.Foundation.Applicative
