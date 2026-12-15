module
public import OpenTuring.Calculus.Applicative.InternalSplitting.Properties

/-! One split is realized either by retaining the current code or by
appending an actual tester to it. Every branch preserves the concrete
definable relation family and all original positive equations. -/
@[expose] public section
namespace OpenTuring.Calculus.Applicative.InternalSplitting.NumericalSignature
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Arithmetic.CodedVector

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable (s : NumericalSignature V)

def Good (base : V → V → Prop) (testers : V) : Prop :=
  PositiveVector testers ∧
  (∀ x y, 0 < x → 0 < y → base x y → s.relationFamily base testers x y) ∧
  s.RawCongruence (s.relationFamily base testers) ∧
  s.RawLaws (s.relationFamily base testers) ∧ RawProper (s.relationFamily base testers)

theorem good_definable {base : V → V → Prop} (defined : ℒₒᵣ-relation base) :
    ℒₒᵣ-predicate (s.Good base) := by
  let := defined
  let family := s.relationFamily_definable defined
  let congruence := s.rawCongruence_definable family
  let laws := s.rawLaws_definable family
  let proper := rawProper_definable family
  unfold Good
  definability

namespace Good
variable {s} {base : V → V → Prop} {testers : V} (h : s.Good base testers)
include h

theorem positive : PositiveVector testers := h.1
theorem contains : Splitting.Below (fun x y : Positive (V := V) => base x.val y.val)
    (s.positiveRelation base testers) := fun {x y} r => h.2.1 _ _ x.property y.property r
theorem congruence : Splitting.Congruence s.positiveSignature (s.positiveRelation base testers) :=
  (s.rawCongruence_iff _).mp h.2.2.1
theorem laws : Splitting.PositiveLaws s.positiveSignature (s.positiveRelation base testers) :=
  (s.rawLaws_iff _).mp h.2.2.2.1
theorem proper : Splitting.Proper (s.positiveRelation base testers) :=
  (rawProper_iff _).mp h.2.2.2.2

omit h in
theorem of_properties (positive : PositiveVector testers)
    (contains : Splitting.Below (fun x y : Positive (V := V) => base x.val y.val)
      (s.positiveRelation base testers))
    (congruence : Splitting.Congruence s.positiveSignature (s.positiveRelation base testers))
    (laws : Splitting.PositiveLaws s.positiveSignature (s.positiveRelation base testers))
    (proper : Splitting.Proper (s.positiveRelation base testers)) : s.Good base testers :=
  ⟨positive,fun x y hx hy r => contains (a := ⟨x,hx⟩) (b := ⟨y,hy⟩) r,
    (s.rawCongruence_iff _).mpr congruence,(s.rawLaws_iff _).mpr laws,(rawProper_iff _).mpr proper⟩

theorem separate : ¬s.positiveRelation base testers
    (Splitting.eye s.positiveSignature) (Splitting.K s.positiveSignature (Splitting.eye s.positiveSignature)) :=
  Splitting.identity_ne_constant h.congruence h.laws h.proper

theorem split_step (left right : Positive (V := V)) :
    ∃ next : V, s.Good base next ∧
      Splitting.Below (s.positiveRelation base testers) (s.positiveRelation base next) ∧
      Splitting.Split s.positiveSignature (s.positiveRelation base next) left right := by
  classical
  by_cases total : ∀ a b, Splitting.EquivAt s.positiveSignature (s.positiveRelation base testers)
      (Splitting.T s.positiveSignature left right) a b
  · exact ⟨testers,h,fun {_ _} r => r,
      Or.inr (Splitting.split_of_total_expansion h.congruence h.laws left right total)⟩
  · let tester := Splitting.T s.positiveSignature left right
    let next := appendVector testers (tester.val ∷ 0)
    have code : s.positiveRelation base next =
        Splitting.EquivAt s.positiveSignature (s.positiveRelation base testers) tester :=
      s.positiveRelation_append base testers tester
    have contains : Splitting.Below (s.positiveRelation base testers) (s.positiveRelation base next) := by
      rw [code]
      exact Splitting.contained h.congruence tester
    have congruence : Splitting.Congruence s.positiveSignature (s.positiveRelation base next) := by
      rw [code]
      exact Splitting.expanded_congruence h.congruence h.laws left right
    have proper : Splitting.Proper (s.positiveRelation base next) := by
      rw [code]
      exact total
    have good : s.Good base next := of_properties
      (by simp [next,h.positive,tester.property])
      (fun {_ _} r => contains (h.contains r)) congruence (h.laws.weaken contains) proper
    refine ⟨next,good,contains,Or.inl ?_⟩
    rw [code]
    exact Splitting.expanded_identifies h.congruence h.laws left right

end Good

theorem good_nil {base : V → V → Prop}
    (congruence : Splitting.Congruence s.positiveSignature (fun x y => base x.val y.val))
    (laws : Splitting.PositiveLaws s.positiveSignature (fun x y => base x.val y.val))
    (proper : Splitting.Proper (fun x y : Positive (V := V) => base x.val y.val)) :
    s.Good base 0 := by
  have empty : s.positiveRelation base 0 = fun x y => base x.val y.val := by
    funext x y
    exact propext (s.relationFamily_nil base _ _)
  apply Good.of_properties positiveVector_nil
  · rw [empty]
    exact fun {_ _} r => r
  · rwa [empty]
  · rwa [empty]
  · rwa [empty]

end OpenTuring.Calculus.Applicative.InternalSplitting.NumericalSignature
