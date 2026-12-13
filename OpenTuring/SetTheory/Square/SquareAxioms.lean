module
public import OpenTuring.SetTheory.Axioms
public import OpenTuring.SetTheory.Square.SquareSchemas
public import OpenTuring.SetTheory.Square.Context
public import OpenTuring.RelationAlgebra.Representation

open OpenTuring.SetTheory.Axioms

open OpenTuring.Logic.Membership
@[expose] public section

universe u v

namespace OpenTuring.SquareRepresentation

open OpenTuring.Calculus.RelationEquations

open OpenTuring.SetTheory.Axioms (fixedExt fixedEmpty fixedPair fixedUnion fixedPower)

open OpenTuring.Logic.FirstOrder Manifest

/-- The fixed membership axioms obtained directly from pictures of
relations. The two remaining fixed axioms need the stage argument. -/
def BaseAxiom (p : Formula) : Prop :=
  p = fixedRefl ∨ p = fixedSym ∨ p = fixedTrans ∨ p = fixedEqElem ∨
  p = fixedExt ∨ p = fixedEmpty ∨ p = fixedPair ∨ p = fixedUnion ∨
  p = fixedPower ∨ p = choiceAxiom

variable {A : Type u} {Point : Type v} {M : Algebra A} {S : SquareRepresentation M Point}

theorem satisfies_choice (P : QuasiProjections S) (hM : M.Models preceding)
    (names : ∀ x, S.Named x)
    (pairs : ∀ a b, ∃ p, OpenTuring.SetTheory.Arithmetic.Pair (S.rel (M.constant .E)) a b p) (env : Nat → Point) :
    eval (S.rel (M.constant .E)) choiceAxiom env := by
  let E := S.rel (M.constant .E)
  let choice := UncheckedSetFormula.every fun family =>
    UncheckedSetFormula.implies (UncheckedSetFormula.eachIn family fun x =>
      UncheckedSetFormula.someIn x fun y => UncheckedSetFormula.eq y y)
      (UncheckedSetFormula.someSet fun f => UncheckedSetFormula.both (UncheckedSetFormula.functionOn f family)
        (UncheckedSetFormula.eachIn family fun x => UncheckedSetFormula.every fun y =>
          UncheckedSetFormula.implies (UncheckedSetFormula.graphValue f x y) (UncheckedSetFormula.mem y x)))
  have meaning : UncheckedSetFormula.holds E choice 0 env (env 0) := by
    simp (disch := omega) only [choice, UncheckedSetFormula.holds_every, UncheckedSetFormula.holds_implies,
      UncheckedSetFormula.holds_eachIn, UncheckedSetFormula.holds_someIn, UncheckedSetFormula.holds_eq, UncheckedSetFormula.holds_someSet,
      UncheckedSetFormula.holds_both, UncheckedSetFormula.holds_functionOn, UncheckedSetFormula.holds_graphValue,
      UncheckedSetFormula.holds_mem, OpenTuring.Store.get_set, OpenTuring.Store.get_set_other, and_true]
    intro family members
    obtain ⟨f, hf, chooses⟩ := choice_function P hM names pairs family members
    exact ⟨f, hf, fun x hx y hxy => chooses x y hx hxy⟩
  exact (eval_congr_bound choiceAxiom choice_closed (fun i hi => by omega)).mp
    (show eval E choiceAxiom (UncheckedSetFormula.assignment 0 env (env 0)) from meaning)

theorem base_axioms (P : QuasiProjections S) (hM : M.Models preceding)
    (names : ∀ x, S.Named x)
    (pairs : ∀ a b, ∃ p, OpenTuring.SetTheory.Arithmetic.Pair (S.rel (M.constant .E)) a b p)
    (p : Formula) (isAxiom : BaseAxiom p) (env : Nat → Point) :
    eval (S.rel (M.constant .E)) p env := by
  rcases isAxiom with h | h | h | h | h | h | h | h | h | h <;> subst p
  · exact fun _ => rfl
  · exact fun _ _ => Eq.symm
  · exact fun _ _ _ => Eq.trans
  · simp only [fixedEqElem, eval, pushValue]
    intro a b c d h₁ h₂ h
    simpa only [← h₁, ← h₂] using h
  · intro x y xy yx
    exact S.extensional hM fun z => ⟨xy z, yx z⟩
  · exact S.exists_empty hM (env 0)
  · intro x y
    obtain ⟨p, hp⟩ := pairs x y
    exact ⟨p, fun z => ⟨(hp z).mp, (hp z).mpr⟩⟩
  · intro x
    obtain ⟨u, hu⟩ := S.union_set hM names pairs x
    exact ⟨u, fun z => ⟨(hu z).mp, (hu z).mpr⟩⟩
  · intro x
    obtain ⟨q, hq⟩ := S.powerset hM names pairs x
    exact ⟨q, fun z => ⟨(hq z).mp, (hq z).mpr⟩⟩
  · exact satisfies_choice P hM names pairs env

structure NamedModel (M : Algebra A) (Point : Type v) extends SetContextWithChoice M Point where
  laws : M.Models preceding
  names : ∀ x, square.Named x
  projections : QuasiProjections square
  movement : ∃ x y, square.rel (M.constant .J) x y ∧ x ≠ y

instance : Coe (NamedModel M Point) (SetContextWithChoice M Point) := ⟨NamedModel.toSetContextWithChoice⟩

theorem namedModel_of_separated {M : Algebra A} {Point : Type v}
    (S : SquareRepresentation M Point) (hM : M.Models preceding)
    (sep : ¬∀ x y, S.rel (M.constant .D) x y ↔ S.rel (M.constant .J) x y) :
    ∃ N : NamedModel M {p : Point // S.Named p}, N.square = S.namedSquare hM := by
  obtain ⟨x, y, hx, hy, move, ne⟩ := S.named_moved hM sep
  obtain ⟨projections⟩ := S.named_hull_projections hM sep
  let square := S.namedSquare hM
  have names := S.every_named hM
  have pairs := S.named_hull_pairs hM sep
  let context : SetContextWithChoice M {x : Point // S.Named x} := {
    square := square
    operations := {
      extensional := square.internal_extensional hM
      emptySet := square.exists_empty hM ⟨x, hx⟩
      pairs := pairs
      powerSet := square.powerset hM names pairs
      unionSet := square.union_set hM names pairs
    }
    subsetRel := square.subset_iff hM
    choiceSet := choice_function projections hM names pairs
    schemas := {
      separation := by
        rintro r ⟨params, formula, scope, meaning⟩ source anchor
        obtain ⟨result, specification⟩ := square.separation projections hM names params formula scope source anchor
        exact ⟨result, fun z => (specification z).trans (and_congr_right fun _ => meaning z anchor)⟩
      replacement := by
        rintro r ⟨params, formula, scope, meaning⟩ functional source
        obtain ⟨result, specification⟩ := definable_image projections hM names params formula scope
          (fun a b c hb hc => functional a b c ((meaning a b).mp hb) ((meaning a c).mp hc)) source
        exact ⟨result, fun z => (specification z).trans
          (exists_congr fun a => and_congr_right fun _ => meaning a z)⟩
    }
  }
  exact ⟨⟨context, hM, names, projections, ⟨⟨x, hx⟩, ⟨y, hy⟩, move,
    fun same => ne (congrArg Subtype.val same)⟩⟩,rfl⟩

theorem namedModel_of_underivability (h : ¬ Derives final (.const .D) (.const .J)) :
    ∃ (A : Type) (M : Algebra A) (Point : Type), Nonempty (NamedModel M Point) := by
  obtain ⟨A,M,Point,S,hM,sep⟩ := RelationLaws.square_of_underivability h
  obtain ⟨N,_⟩ := S.namedModel_of_separated hM sep
  exact ⟨A,M,_,⟨N⟩⟩

end OpenTuring.SquareRepresentation
