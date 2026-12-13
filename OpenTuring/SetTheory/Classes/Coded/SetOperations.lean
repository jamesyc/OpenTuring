module
public import OpenTuring.SetTheory.Coding.ElementarySets
public import Foundation.FirstOrder.SetTheory.Z.Z
public import OpenTuring.FirstOrder.MembershipFragment
public import OpenTuring.Store
public import Init.Ext
public import Mathlib.Basic.Logic.Basic

@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.RelativeSetOperations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment OpenTuring.SetTheory.Coding.AssignmentCode
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

local notation "Point" => Domain (fun (x y : V) => x ∈ y)

theorem union_power (X : V) : ⋃ˢ ℘ X = X := by
  apply mem_ext_iff.mpr
  intro z
  rw [mem_sUnion_iff]
  exact ⟨fun ⟨Y, inside, member⟩ => (mem_power_iff.mp inside) z member,
    fun member => ⟨X, self_mem_power X, member⟩⟩

private def matchMembership {n : Nat} (test : Formula (n + 1 + 1)) : Formula (n + 1) :=
  .universal ((Formula.imp (.mem 0 1) test).conjunction (.imp test (.mem 0 1)))

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
private theorem matchMembership_eval {D : V} {n : Nat} (test : Formula (n + 1 + 1)) (env : Fin (n + 1) → Point D) :
    (matchMembership test).eval (domainMem D) env ↔
      ∀ z : Point D, z.val ∈ (env 0).val ↔ test.eval (domainMem D) (Fin.cases z env) := by
  simp only [matchMembership, Formula.eval_universal, Formula.eval_conjunction, Formula.eval]
  exact forall_congr' fun z => iff_iff_implies_and_implies.symm

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
private theorem preserve {D : V} {f : Point D → Point D} {n : Nat}
    (elementary : Elementary (domainMem D) f) (test : Formula (n + 1 + 1)) (env : Fin (n + 1) → Point D)
    (before : ∀ z : Point D, z.val ∈ (env 0).val ↔ test.eval (domainMem D) (Fin.cases z env)) :
    ∀ z : Point D, z.val ∈ (f (env 0)).val ↔ test.eval (domainMem D) (Fin.cases z (f ∘ env)) :=
  (matchMembership_eval test (f ∘ env)).mp ((elementary _ env).mp ((matchMembership_eval test env).mpr before))

private def unionTest : Formula 3 := .ex ((Formula.mem 1 0).conjunction (.mem 0 3))

/-- Union in a transitive domain is interpreted by the same membership
formula as in the ambient model whenever the result lies in the domain. -/
theorem preserves_union {D : V} (transitive : IsTransitive D) {f : Point D → Point D}
    (elementary : Elementary (domainMem D) f) {out A : Point D}
    (shape : out.val = ⋃ˢ A.val) : (f out).val = ⋃ˢ (f A).val := by
  have before (z : Point D) : z.val ∈ out.val ↔ ∃ x : Point D, z.val ∈ x.val ∧ x.val ∈ A.val := by
    rw [shape, mem_sUnion_iff]
    exact ⟨fun ⟨x, hx, member⟩ => ⟨⟨x, transitive.transitive _ A.property x hx⟩, member, hx⟩,
      fun ⟨x, member, hx⟩ => ⟨x.val, hx, member⟩⟩
  have evaluate (env : Fin 2 → Point D) (z : Point D) :
      unionTest.eval (domainMem D) (Fin.cases z env) ↔ ∃ x : Point D, z.val ∈ x.val ∧ x.val ∈ (env 1).val := by
    simp only [unionTest, Formula.eval, Formula.eval_conjunction]; rfl
  let env : Fin 2 → Point D := ![out, A]
  have after := preserve elementary unionTest env (fun z => (before z).trans (evaluate env z).symm)
  apply mem_ext_iff.mpr
  intro z
  rw [mem_sUnion_iff]
  constructor
  · intro hz
    let p : Point D := ⟨z, transitive.transitive _ (f out).property z hz⟩
    obtain ⟨x, member, inside⟩ := (evaluate (f ∘ env) p).mp ((after p).mp hz)
    exact ⟨x.val, inside, member⟩
  · rintro ⟨x, inside, member⟩
    let q : Point D := ⟨x, transitive.transitive _ (f A).property x inside⟩
    let p : Point D := ⟨z, transitive.transitive _ q.property z member⟩
    exact (after p).mpr ((evaluate (f ∘ env) p).mpr ⟨q, member, inside⟩)

private def updateTest (remove : Bool) : Formula 4 :=
  if remove then (Formula.mem 0 2).conjunction ((Formula.eq 0 3).negation)
  else .imp ((Formula.eq 0 3).negation) (.mem 0 2)

private theorem updateTest_eval {D : V} (remove : Bool) (env : Fin 3 → Point D) (z : Point D) :
    (updateTest remove).eval (domainMem D) (Fin.cases z env) ↔
      z.val ∈ (if remove then (env 1).val \ {(env 2).val} else insert (env 2).val (env 1).val) := by
  classical
  cases remove <;> simp [updateTest, Formula.eval, mem_sdiff_iff, Subtype.ext_iff, imp_iff_not_or] <;> rfl

private theorem preserves_update {D : V} (transitive : IsTransitive D) {f : Point D → Point D}
    (elementary : Elementary (domainMem D) f) (remove : Bool) {out A x : Point D}
    (shape : out.val = if remove then A.val \ {x.val} else insert x.val A.val) :
    (f out).val = if remove then (f A).val \ {(f x).val} else insert (f x).val (f A).val := by
  let env : Fin 3 → Point D := ![out, A, x]
  have after := preserve elementary (updateTest remove) env fun z => by
    rw [updateTest_eval]
    change z.val ∈ out.val ↔ _
    rw [shape]; rfl
  apply mem_ext_iff.mpr
  intro z
  have transport (hz : z ∈ D) := (after ⟨z, hz⟩).trans (updateTest_eval remove (f ∘ env) ⟨z, hz⟩)
  refine ⟨fun hz => (transport (transitive.transitive _ (f out).property z hz)).mp hz, ?_⟩
  intro hz
  have contained : z ∈ D := by
    cases remove
    · rcases mem_insert.mp hz with rfl | old
      · exact (f x).property
      · exact transitive.transitive _ (f A).property z old
    · exact transitive.transitive _ (f A).property z (mem_sdiff_iff.mp hz).1
  exact (transport contained).mpr hz

theorem preserves_delete {D : V} (transitive : IsTransitive D) {f : Point D → Point D}
    (elementary : Elementary (domainMem D) f) {out A x : Point D} (shape : out.val = A.val \ {x.val}) :
    (f out).val = (f A).val \ {(f x).val} := preserves_update transitive elementary true shape

theorem preserves_insert {D : V} (transitive : IsTransitive D) {f : Point D → Point D}
    (elementary : Elementary (domainMem D) f) {out A x : Point D} (shape : out.val = insert x.val A.val) :
    (f out).val = insert (f x).val (f A).val := preserves_update transitive elementary false shape

private noncomputable def combineSets (difference : Bool) (A B : V) : V := if difference then A \ B else A ∩ B

private def combineTest (difference : Bool) : Formula 4 :=
  (Formula.mem 0 2).conjunction (if difference then (Formula.mem 0 3).negation else .mem 0 3)

private theorem combineTest_eval {D : V} (difference : Bool) (v : Fin 3 → Point D) (z : Point D) :
    (combineTest difference).eval (domainMem D) (Fin.cases z v) ↔
      z.val ∈ combineSets difference (v 1).val (v 2).val := by
  cases difference <;> simp [combineTest, combineSets, Formula.eval] <;> rfl

private theorem preserves_combine {D : V} (transitive : IsTransitive D) {f : Point D → Point D}
    (elementary : Elementary (domainMem D) f) (difference : Bool) {out A B : Point D}
    (shape : out.val = combineSets difference A.val B.val) :
    (f out).val = combineSets difference (f A).val (f B).val := by
  let v : Fin 3 → Point D := ![out, A, B]
  have after := preserve elementary (combineTest difference) v fun z => by
    rw [combineTest_eval]
    exact Iff.of_eq (congrArg (fun t : V => z.val ∈ t) shape)
  apply mem_ext_iff.mpr
  intro z
  have transport (hz : z ∈ D) := (after ⟨z, hz⟩).trans (combineTest_eval difference (f ∘ v) ⟨z, hz⟩)
  refine ⟨fun hz => (transport (transitive.transitive _ (f out).property z hz)).mp hz, fun hz => ?_⟩
  have inA : z ∈ (f A).val := by cases difference <;> simp_all [combineSets]
  exact (transport (transitive.transitive _ (f A).property z inA)).mpr hz

theorem preserves_inter {D : V} (transitive : IsTransitive D) {f : Point D → Point D}
    (elementary : Elementary (domainMem D) f) {out A B : Point D} (shape : out.val = A.val ∩ B.val) :
    (f out).val = (f A).val ∩ (f B).val :=
  preserves_combine transitive elementary false shape

theorem preserves_sdiff {D : V} (transitive : IsTransitive D) {f : Point D → Point D}
    (elementary : Elementary (domainMem D) f) {out A B : Point D} (shape : out.val = A.val \ B.val) :
    (f out).val = (f A).val \ (f B).val :=
  preserves_combine transitive elementary true shape

end OpenTuring.SetTheory.RelativeSetOperations
