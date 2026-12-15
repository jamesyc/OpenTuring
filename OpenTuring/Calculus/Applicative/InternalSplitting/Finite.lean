module
public import OpenTuring.Calculus.Applicative.InternalSplitting.Extension

/-! Finite splitting inside arbitrary PA models. Requests form an actual
internal finite set of pairs; the output is one internal vector of testers
for the fixed relation formula. No external enumeration or finite list of
standard length is used in the induction. -/
@[expose] public section
namespace OpenTuring.Calculus.Applicative.InternalSplitting.NumericalSignature
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable (s : NumericalSignature V)

def Resolved (base : V → V → Prop) (testers left right : V) : Prop :=
  s.relationFamily base testers left right ∨
    ∀ u v, 0 < u → 0 < v → s.relationFamily base testers
      (s.app (s.test left right) u) (s.app (s.test left right) v)

theorem resolved_definable {base : V → V → Prop} (defined : ℒₒᵣ-relation base) :
    ℒₒᵣ-relation₃ (s.Resolved base) := by
  let := s.relationFamily_definable defined
  unfold Resolved test
  definability

theorem resolved_iff (base : V → V → Prop) (testers : V) (left right : Positive (V := V)) :
    s.Resolved base testers left.val right.val ↔
      Splitting.Split s.positiveSignature (s.positiveRelation base testers) left right := by
  constructor
  · rintro (same | constant)
    · exact Or.inl same
    · exact Or.inr (fun u v => constant u.val v.val u.property v.property)
  · rintro (same | constant)
    · exact Or.inl same
    · exact Or.inr (fun u v hu hv => constant ⟨u,hu⟩ ⟨v,hv⟩)

theorem resolved_mono {base : V → V → Prop} {before after left right : V}
    (contains : Splitting.Below (s.positiveRelation base before) (s.positiveRelation base after))
    (leftPositive : 0 < left) (rightPositive : 0 < right)
    (resolved : s.Resolved base before left right) : s.Resolved base after left right := by
  apply (s.resolved_iff base after ⟨left,leftPositive⟩ ⟨right,rightPositive⟩).mpr
  rcases (s.resolved_iff base before ⟨left,leftPositive⟩ ⟨right,rightPositive⟩).mp resolved with same | constant
  · exact Or.inl (contains same)
  · exact Or.inr (fun u v => contains (constant u v))

section PA
variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem finite_split {base : V → V → Prop} (defined : ℒₒᵣ-relation base)
    (congruence : Splitting.Congruence s.positiveSignature (fun x y => base x.val y.val))
    (laws : Splitting.PositiveLaws s.positiveSignature (fun x y => base x.val y.val))
    (proper : Splitting.Proper (fun x y : Positive (V := V) => base x.val y.val))
    (requests : V) (positive : ∀ pair ∈ requests, 0 < π₁ pair ∧ 0 < π₂ pair) :
    ∃ testers : V, s.Good base testers ∧
      ∀ pair ∈ requests, s.Resolved base testers (π₁ pair) (π₂ pair) := by
  classical
  have initial : ∀ limit : V, ∃ testers : V, s.Good base testers ∧
      ∀ pair < limit, pair ∈ requests → s.Resolved base testers (π₁ pair) (π₂ pair) := by
    apply OpenTuring.ArithmeticModel.induction
    · let := s.good_definable defined
      let := s.resolved_definable defined
      definability
    · exact ⟨0,s.good_nil congruence laws proper,by simp⟩
    · rintro limit ⟨testers,good,earlier⟩
      by_cases member : limit ∈ requests
      · have pos := positive limit member
        obtain ⟨next,nextGood,contains,split⟩ := good.split_step ⟨π₁ limit,pos.1⟩ ⟨π₂ limit,pos.2⟩
        refine ⟨next,nextGood,?_⟩
        intro pair within pairMember
        rcases lt_or_eq_of_le (le_iff_lt_succ.mpr within) with before | rfl
        · exact s.resolved_mono contains (positive pair pairMember).1 (positive pair pairMember).2
            (earlier pair before pairMember)
        · exact (s.resolved_iff base next ⟨π₁ pair,pos.1⟩ ⟨π₂ pair,pos.2⟩).mpr split
      · refine ⟨testers,good,?_⟩
        intro pair within pairMember
        rcases lt_or_eq_of_le (le_iff_lt_succ.mpr within) with before | rfl
        · exact earlier pair before pairMember
        · exact (member pairMember).elim
  obtain ⟨testers,good,resolved⟩ := initial requests
  exact ⟨testers,good,fun pair member => resolved pair (lt_of_mem member) member⟩

end PA
end OpenTuring.Calculus.Applicative.InternalSplitting.NumericalSignature
