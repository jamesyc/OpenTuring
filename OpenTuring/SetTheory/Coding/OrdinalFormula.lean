module
public import OpenTuring.FirstOrder.MembershipFragment
public import Foundation.FirstOrder.SetTheory.Ordinal

/-! The finite ordinal formula is absolute on any transitive substructure. -/
@[expose] public section
namespace OpenTuring.SetTheory.Coding.SetElementarity
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
variable {V : Type*} [SetStructure V]

def ordinalFormula : Formula 1 :=
  let transitive : Formula 3 := .imp ((.mem 0 1 : Formula 3).conjunction (.mem 1 2)) (.mem 0 2)
  let order : Formula 3 := .imp ((.mem 1 0 : Formula 3).negation)
    (.imp ((.eq 1 0 : Formula 3).negation) (.mem 0 1))
  let trichotomy : Formula 3 := .imp ((.mem 1 2 : Formula 3).conjunction (.mem 0 2)) order
  transitive.universal.universal.conjunction trichotomy.universal.universal

theorem ordinal_formula_eval {P : V → Prop} (transitive : ∀ a, P a → ∀ b ∈ a, P b) (x : Subtype P) :
    ordinalFormula.eval (fun a b : Subtype P => a.val ∈ b.val) ![x] ↔ IsOrdinal x.val := by
  classical
  simp only [ordinalFormula, Formula.eval_conjunction, Formula.eval_universal, Formula.eval, Formula.eval_negation]
  change ((∀ y z : Subtype P, z.val ∈ y.val ∧ y.val ∈ x.val → z.val ∈ x.val) ∧
    (∀ y z : Subtype P, y.val ∈ x.val ∧ z.val ∈ x.val →
      (y.val ∈ z.val → False) → ((y = z → False) → z.val ∈ y.val))) ↔ IsOrdinal x.val
  rw [isOrdinal_iff]
  constructor
  · rintro ⟨trans, tri⟩
    let point (a : V) (inside : a ∈ x.val) : Subtype P := ⟨a, transitive _ x.property _ inside⟩
    refine ⟨⟨?_⟩, ?_⟩
    · intro y hy z hz
      let y' := point y hy
      let z' : Subtype P := ⟨z, transitive _ y'.property _ hz⟩
      exact trans y' z' ⟨hz, hy⟩
    · intro y hy z hz
      let y' := point y hy
      let z' := point z hz
      by_cases left : y ∈ z
      · exact Or.inl left
      by_cases same : y = z
      · exact Or.inr (Or.inl same)
      exact Or.inr (Or.inr (tri y' z' ⟨hy, hz⟩ left (fun eq => same (congrArg Subtype.val eq))))
  · rintro ⟨trans, tri⟩
    refine ⟨fun y z h => trans.transitive _ h.2 _ h.1, fun y z h left middle => ?_⟩
    rcases tri _ h.1 _ h.2 with hy | eq | hz
    · exact (left hy).elim
    · exact (middle (Subtype.ext eq)).elim
    · exact hz

end OpenTuring.SetTheory.Coding.SetElementarity
