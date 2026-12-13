module
public import OpenTuring.SetTheory.Coding.GraphPreimage
public import OpenTuring.FirstOrder.MembershipFragment
public import OpenTuring.SetTheory.Rank.CarrierPairs
public import Foundation.FirstOrder.SetTheory.BST.BST
public import OpenTuring.Store
public import OpenTuring.SetTheory.Coding.SetAssignments
public import OpenTuring.SetTheory.Coding.ElementarySets
public import Init.Classical
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Basic.Logic.Basic

@[expose] public section


open OpenTuring.SetTheory.Coding.FormulaWords

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.RankStage

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem unorderedPairFormula unorderedPairFormula_eval)
open OpenTuring.SetTheory (boundedPreimage mem_boundedPreimage_at)
open OpenTuring.FirstOrder.MembershipFragment (rename rename_eval)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => Domain (fun (x y : V) => x ∈ y)

def orderedPairFormula : Formula 3 :=
  .ex (.ex ((rename unorderedPairFormula ![1, 3, 3]).conjunction
    ((rename unorderedPairFormula ![0, 3, 4]).conjunction (rename unorderedPairFormula ![2, 1, 0]))))

theorem orderedPairFormula_eval {D : V} (transitive : IsTransitive D) (p a b : Point D) :
    orderedPairFormula.eval (domainMem D) ![p, a, b] ↔ p.val = (⟨a.val, b.val⟩ₖ : V) := by
  let args (u v : Point D) : Fin 5 → Point D := Fin.cases v (Fin.cases u ![p, a, b])
  have eval (u v : Point D) (indices : Fin 3 → Fin 5) :
      (rename unorderedPairFormula indices).eval (domainMem D) (args u v) ↔
        (args u v (indices 0)).val = {(args u v (indices 1)).val, (args u v (indices 2)).val} := by
    rw [rename_eval, Matrix.fun_eq_vec_three (args u v ∘ indices)]
    exact unorderedPairFormula_eval transitive _ _ _
  simp only [args] at eval
  simp only [orderedPairFormula, Formula.eval_conjunction, Formula.eval, eval]
  change (∃ u v : Point D, u.val = {a.val, a.val} ∧ v.val = {a.val, b.val} ∧ p.val = {u.val, v.val}) ↔ _
  constructor
  · rintro ⟨u, v, uEq, vEq, pq⟩
    simpa [kpair, uEq, vEq] using pq
  · intro shape
    have first : ({a.val} : V) ∈ p.val := by simp [shape, kpair]
    have second : ({a.val, b.val} : V) ∈ p.val := by simp [shape, kpair]
    refine ⟨⟨_, transitive.transitive p.val p.property _ first⟩,
      ⟨_, transitive.transitive p.val p.property _ second⟩, by simp, rfl, ?_⟩
    exact shape

private theorem ext_test {D A B : V} (transitive : IsTransitive D) (inside : A ∈ D) (bounded : B ⊆ D) :
    (∀ q : Point D, (q.val ∈ A → q.val ∈ B) ∧ (q.val ∈ B → q.val ∈ A)) ↔ A = B := by
  constructor
  · intro test
    apply mem_ext_iff.mpr
    intro q
    exact ⟨fun h => (test ⟨q, transitive.transitive A inside q h⟩).1 h,
      fun h => (test ⟨q, bounded q h⟩).2 h⟩
  · rintro rfl q
    exact ⟨id, id⟩

def tagPiece (set tag : Fin 6) : Formula 6 :=
  .ex ((.mem 0 set.succ : Formula 7).conjunction (rename orderedPairFormula ![1, tag.succ, 0]))

private theorem tagPiece_eval {D : V} (transitive : IsTransitive D) (v : Fin 6 → Point D) (set tag : Fin 6) :
    (tagPiece set tag).eval (domainMem D) v ↔ ∃ x ∈ (v set).val, (v 0).val = (⟨(v tag).val, x⟩ₖ : V) := by
  have reads (x : Point D) : (rename orderedPairFormula (![1, tag.succ, 0] : Fin 3 → Fin 7)).eval
      (domainMem D) (Fin.cases x v) ↔ (v 0).val = (⟨(v tag).val, x.val⟩ₖ : V) := by
    rw [rename_eval, Matrix.fun_eq_vec_three (Fin.cases x v ∘ (![1, tag.succ, 0] : Fin 3 → Fin 7))]
    exact orderedPairFormula_eval transitive _ _ _
  simp only [tagPiece, Formula.eval, Formula.eval_conjunction, reads]
  exact ⟨fun ⟨x, present, shape⟩ => ⟨x.val, present, shape⟩, fun ⟨x, present, shape⟩ =>
    ⟨⟨x, transitive.transitive _ (v set).property x present⟩, present, shape⟩⟩

def twoTags : Formula 6 := .imp (tagPiece 2 4).negation (tagPiece 3 5)

def taggedPairShape : Formula 5 := .universal
  ((Formula.imp (.mem 0 1) twoTags).conjunction (.imp twoTags (.mem 0 1)))

private theorem taggedPairShape_eval {D : V} (transitive : IsTransitive D) (v : Fin 5 → Point D)
    (bounded : taggedPair (v 3).val (v 4).val (v 1).val (v 2).val ⊆ D) :
    taggedPairShape.eval (domainMem D) v ↔ (v 0).val = taggedPair (v 3).val (v 4).val (v 1).val (v 2).val := by
  classical
  have reads (q : Point D) : twoTags.eval (domainMem D) (Fin.cases q v) ↔
      q.val ∈ taggedPair (v 3).val (v 4).val (v 1).val (v 2).val := by
    simp only [twoTags, Formula.eval, Formula.eval_negation, tagPiece_eval transitive, mem_taggedPair,
      imp_iff_not_or, not_not]
    rfl
  simp only [taggedPairShape, Formula.eval_universal, Formula.eval_conjunction, Formula.eval, reads]
  exact ext_test transitive (v 0).property bounded

def codeMembership (shape : Formula 5) : Formula 5 :=
  .ex ((rename shape ![0, 1, 2, 4, 5]).conjunction (.mem 0 3))

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem codeMembership_eval {D : V} {shape : Formula 5} {code : V} (v : Fin 5 → Point D)
    (known : code ∈ D) (test : ∀ p : Point D,
      shape.eval (domainMem D) ((Fin.cases p v) ∘ (![0, 1, 2, 4, 5] : Fin 5 → Fin 6)) ↔ p.val = code) :
    (codeMembership shape).eval (domainMem D) v ↔ code ∈ (v 2).val := by
  simp only [codeMembership, Formula.eval, Formula.eval_conjunction, rename_eval, test]
  exact ⟨fun ⟨p, eq, hp⟩ => eq ▸ hp, fun inside => ⟨⟨code, known⟩, rfl, inside⟩⟩

/-- An edge of a rank-bounded encoded relation is first-order in the
carrier's power set. Arguments are the endpoints, code and two tags. -/
def encodedEdgeFormula : Formula 5 := codeMembership taggedPairShape

theorem encodedEdgeFormula_eval {D : V} (transitive : IsTransitive D) (v : Fin 5 → Point D)
    (known : taggedPair (v 3).val (v 4).val (v 0).val (v 1).val ∈ D) :
    encodedEdgeFormula.eval (domainMem D) v ↔ taggedPair (v 3).val (v 4).val (v 0).val (v 1).val ∈ (v 2).val :=
  codeMembership_eval v known fun _ => taggedPairShape_eval transitive _ (transitive.transitive _ known)

def taggedMembershipTest : Formula 6 :=
  .imp (rename orderedPairFormula ![0, 4, 2]).negation
    (.ex ((.mem 0 4 : Formula 7).conjunction (rename orderedPairFormula ![1, 6, 0])))

def taggedShape : Formula 5 := .universal
  ((Formula.imp (.mem 0 1) taggedMembershipTest).conjunction (.imp taggedMembershipTest (.mem 0 1)))

private theorem taggedMembershipTest_eval {D : V} (transitive : IsTransitive D) (q : Point D)
    (v : Fin 5 → Point D) :
    taggedMembershipTest.eval (domainMem D) (Fin.cases q v) ↔ q.val ∈ tagged (v 3).val (v 4).val (v 1).val (v 2).val := by
  classical
  have marker : (rename orderedPairFormula (![0, 4, 2] : Fin 3 → Fin 6)).eval (domainMem D) (Fin.cases q v) ↔
      q.val = (⟨(v 3).val, (v 1).val⟩ₖ : V) := by
    rw [rename_eval, Matrix.fun_eq_vec_three (Fin.cases q v ∘ (![0, 4, 2] : Fin 3 → Fin 6))]
    exact orderedPairFormula_eval transitive q (v 3) (v 1)
  have body (x : Point D) : (rename orderedPairFormula (![1, 6, 0] : Fin 3 → Fin 7)).eval (domainMem D)
      (Fin.cases x (Fin.cases q v)) ↔ q.val = (⟨(v 4).val, x.val⟩ₖ : V) := by
    rw [rename_eval, Matrix.fun_eq_vec_three (Fin.cases x (Fin.cases q v) ∘ (![1, 6, 0] : Fin 3 → Fin 7))]
    exact orderedPairFormula_eval transitive q (v 4) x
  simp only [taggedMembershipTest, Formula.eval, Formula.eval_negation, Formula.eval_conjunction, marker, body]
  rw [mem_tagged, imp_iff_not_or, not_not]
  change (q.val = ⟨(v 3).val, (v 1).val⟩ₖ ∨ ∃ x : Point D, x.val ∈ (v 2).val ∧ q.val = ⟨(v 4).val, x.val⟩ₖ) ↔ _
  apply or_congr Iff.rfl
  exact ⟨fun ⟨x, hx, eq⟩ => ⟨x.val, hx, eq⟩, fun ⟨x, hx, eq⟩ =>
    ⟨⟨x, transitive.transitive _ (v 2).property x hx⟩, hx, eq⟩⟩

private theorem taggedShape_eval {D : V} (transitive : IsTransitive D) (v : Fin 5 → Point D)
    (bounded : tagged (v 3).val (v 4).val (v 1).val (v 2).val ⊆ D) :
    taggedShape.eval (domainMem D) v ↔ (v 0).val = tagged (v 3).val (v 4).val (v 1).val (v 2).val := by
  simp only [taggedShape, Formula.eval_universal, Formula.eval_conjunction, Formula.eval, taggedMembershipTest_eval transitive]
  change (∀ q : Point D,
      (q.val ∈ (v 0).val → q.val ∈ tagged (v 3).val (v 4).val (v 1).val (v 2).val) ∧
      (q.val ∈ tagged (v 3).val (v 4).val (v 1).val (v 2).val → q.val ∈ (v 0).val)) ↔ _
  exact ext_test transitive (v 0).property bounded

/-- Membership of a tagged object, taking index, payload, family and
the two tags as arguments. -/
def taggedInTest : Formula 5 := codeMembership taggedShape

private theorem taggedInTest_eval {D : V} (transitive : IsTransitive D) (v : Fin 5 → Point D)
    (known : tagged (v 3).val (v 4).val (v 0).val (v 1).val ∈ D) :
    taggedInTest.eval (domainMem D) v ↔ tagged (v 3).val (v 4).val (v 0).val (v 1).val ∈ (v 2).val :=
  codeMembership_eval v known fun _ => taggedShape_eval transitive _ (transitive.transitive _ known)

def sectionFormula : Formula 6 := .universal (.imp (.mem 0 4)
  ((Formula.imp (.mem 0 2) (rename taggedInTest ![1, 0, 3, 5, 6])).conjunction
    (.imp (rename taggedInTest ![1, 0, 3, 5, 6]) (.mem 0 2))))

/-- Read the section of an encoded family in a transitive rank domain.
The arguments are index, section, encoded family, carrier and the tags. -/
theorem sectionFormula_eval {D : V} (transitive : IsTransitive D) (v : Fin 6 → Point D)
    (known : ∀ t ∈ (v 3).val, tagged (v 4).val (v 5).val (v 0).val t ∈ D) :
    sectionFormula.eval (domainMem D) v ↔
      ∀ t ∈ (v 3).val, t ∈ (v 1).val ↔ tagged (v 4).val (v 5).val (v 0).val t ∈ (v 2).val := by
  have read (t : Point D) (inside : t.val ∈ (v 3).val) :
      (rename taggedInTest (![1, 0, 3, 5, 6] : Fin 5 → Fin 7)).eval (domainMem D) (Fin.cases t v) ↔
        tagged (v 4).val (v 5).val (v 0).val t.val ∈ (v 2).val := by
    rw [rename_eval]
    exact taggedInTest_eval transitive _ (known t.val inside)
  simp only [sectionFormula, Formula.eval_universal, Formula.eval, Formula.eval_conjunction]
  constructor
  · intro h t ht
    let x : Point D := ⟨t, transitive.transitive _ (v 3).property t ht⟩
    exact ⟨fun inSection => (read x ht).mp ((h x ht).1 inSection),
      fun inCode => (h x ht).2 ((read x ht).mpr inCode)⟩
  · intro h t ht
    exact ⟨fun inSection => (read t ht).mpr ((h t.val ht).mp inSection),
      fun inCode => (h t.val ht).mpr ((read t ht).mp inCode)⟩

def intersectionFormula : Formula 5 := .ex ((.mem 0 3 : Formula 6).conjunction
  (.universal (.imp (.mem 0 3) (rename taggedInTest ![0, 1, 2, 5, 6]))))

/-- Read the existence of an object in all sections of the encoded
family. The arguments are the family, index set, carrier and tags. -/
theorem intersectionFormula_eval {D : V} (transitive : IsTransitive D) (v : Fin 5 → Point D)
    (known : ∀ i ∈ (v 1).val, ∀ t ∈ (v 2).val, tagged (v 3).val (v 4).val i t ∈ D) :
    intersectionFormula.eval (domainMem D) v ↔
      ∃ t ∈ (v 2).val, ∀ i ∈ (v 1).val, tagged (v 3).val (v 4).val i t ∈ (v 0).val := by
  have read (i t : Point D) (hi : i.val ∈ (v 1).val) (ht : t.val ∈ (v 2).val) :
      (rename taggedInTest (![0, 1, 2, 5, 6] : Fin 5 → Fin 7)).eval (domainMem D) (Fin.cases i (Fin.cases t v)) ↔
        tagged (v 3).val (v 4).val i.val t.val ∈ (v 0).val := by
    rw [rename_eval]
    exact taggedInTest_eval transitive _ (known i.val hi t.val ht)
  simp only [intersectionFormula, Formula.eval, Formula.eval_conjunction, Formula.eval_universal]
  constructor
  · rintro ⟨t, ht, every⟩
    refine ⟨t.val, ht, fun i hi => ?_⟩
    let index : Point D := ⟨i, transitive.transitive _ (v 1).property i hi⟩
    exact (read index t hi ht).mp (every index hi)
  · rintro ⟨t, ht, every⟩
    let value : Point D := ⟨t, transitive.transitive _ (v 2).property t ht⟩
    exact ⟨value, ht, fun i hi => (read i value hi ht).mpr (every i.val hi)⟩

def preimageTest : Formula 5 := (.mem 0 2 : Formula 5).conjunction
  (.ex ((.mem 0 5 : Formula 6).conjunction
    (.ex ((.mem 0 5 : Formula 7).conjunction (rename orderedPairFormula ![0, 2, 1])))))

private theorem preimageTest_eval {D : V} (transitive : IsTransitive D) (t : Point D) (v : Fin 4 → Point D) :
    preimageTest.eval (domainMem D) (Fin.cases t v) ↔ t.val ∈ boundedPreimage (v 1).val (v 2).val (v 3).val := by
  have shape (u p : Point D) : (rename orderedPairFormula (![0, 2, 1] : Fin 3 → Fin 7)).eval (domainMem D)
      (Fin.cases p (Fin.cases u (Fin.cases t v))) ↔ p.val = (⟨t.val, u.val⟩ₖ : V) := by
    rw [rename_eval, Matrix.fun_eq_vec_three (Fin.cases p (Fin.cases u (Fin.cases t v)) ∘ (![0, 2, 1] : Fin 3 → Fin 7))]
    exact orderedPairFormula_eval transitive p t u
  simp only [preimageTest, Formula.eval_conjunction, Formula.eval, shape]
  change (t.val ∈ (v 1).val ∧ ∃ u : Point D, u.val ∈ (v 3).val ∧ ∃ p : Point D,
    p.val ∈ (v 2).val ∧ p.val = ⟨t.val, u.val⟩ₖ) ↔ _
  rw [mem_boundedPreimage_at]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨u, hu, p, hp, eq⟩
    exact ⟨u.val, hu, (at_iff_mem_kpair _ _ _).mpr (eq ▸ hp)⟩
  · rintro ⟨u, hu, atU⟩
    have pair := (at_iff_mem_kpair _ _ _).mp atU
    exact ⟨⟨u, transitive.transitive _ (v 3).property u hu⟩, hu,
      ⟨_, transitive.transitive _ (v 2).property _ pair⟩, pair, rfl⟩

/-- In a transitive domain, these four arguments describe the bounded
inverse image along the given set graph. -/
def preimageFormula : Formula 4 := .universal
  ((Formula.imp (.mem 0 1) preimageTest).conjunction (.imp preimageTest (.mem 0 1)))

theorem preimageFormula_eval {D : V} (transitive : IsTransitive D) (v : Fin 4 → Point D) :
    preimageFormula.eval (domainMem D) v ↔ (v 0).val = boundedPreimage (v 1).val (v 2).val (v 3).val := by
  simp only [preimageFormula, Formula.eval_universal, Formula.eval_conjunction, Formula.eval, preimageTest_eval transitive]
  exact ext_test transitive (v 0).property fun _ h =>
    transitive.transitive _ (v 1).property _ (mem_boundedPreimage_at.mp h).1

end OpenTuring.SetTheory.RankStage
