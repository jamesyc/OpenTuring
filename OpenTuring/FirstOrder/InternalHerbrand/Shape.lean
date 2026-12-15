module
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import OpenTuring.Arithmetic.FullInduction

/-! A model-internal recognizer for existential prefixes of quantifier-free
matrices. The three values distinguish a quantifier-free formula, a nonempty
existential prefix, and all other shapes. Formula and term codes can be
nonstandard; the recognizer uses the existing total formula recursion. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalHerbrand
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

open Classical in
noncomputable def booleanShape (left right : V) : V :=
  if left = 0 ∧ right = 0 then 0 else 2

open Classical in
noncomputable def existentialShape (body : V) : V := if body < 2 then 1 else 2

@[simp] theorem booleanShape_zero (left right : V) :
    booleanShape left right = 0 ↔ left = 0 ∧ right = 0 := by
  simp [booleanShape]

@[simp] theorem booleanShape_lt_two (left right : V) :
    booleanShape left right < 2 ↔ left = 0 ∧ right = 0 := by
  unfold booleanShape
  split_ifs <;> simp_all

@[simp] theorem existentialShape_ne_zero (body : V) : existentialShape body ≠ 0 := by
  unfold existentialShape
  split_ifs <;> simp_all

@[simp] theorem existentialShape_lt_two (body : V) :
    existentialShape body < 2 ↔ body < 2 := by
  unfold existentialShape
  split_ifs <;> simp_all

namespace PrefixShape

def blueprint : UformulaRec1.Blueprint where
  rel := .mkSigma “y param k R v. y = 0”
  nrel := .mkSigma “y param k R v. y = 0”
  verum := .mkSigma “y param. y = 0”
  falsum := .mkSigma “y param. y = 0”
  and := .mkSigma “y param p q a b. (a = 0 ∧ b = 0 ∧ y = 0) ∨ (¬(a = 0 ∧ b = 0) ∧ y = 2)”
  or := .mkSigma “y param p q a b. (a = 0 ∧ b = 0 ∧ y = 0) ∨ (¬(a = 0 ∧ b = 0) ∧ y = 2)”
  all := .mkSigma “y param p ys. y = 2”
  exs := .mkSigma “y param p ys. ∃ a, !nthDef a ys 0 ∧ ((a < 2 ∧ y = 1) ∨ (¬a < 2 ∧ y = 2))”

noncomputable def construction : UformulaRec1.Construction V blueprint where
  rel {_} := fun _ _ _ => 0
  nrel {_} := fun _ _ _ => 0
  verum {_} := 0
  falsum {_} := 0
  and {_} := fun _ _ a b => booleanShape a b
  or {_} := fun _ _ a b => booleanShape a b
  all {_} := fun _ _ => 2
  exs {_} := fun _ ys => existentialShape ys.[0]
  rel_defined := .mk fun v => by simp [blueprint]
  nrel_defined := .mk fun v => by simp [blueprint]
  verum_defined := .mk fun v => by simp [blueprint]
  falsum_defined := .mk fun v => by simp [blueprint]
  and_defined := .mk fun v => by
    simp only [blueprint,booleanShape]
    split_ifs <;> simp_all <;> tauto
  or_defined := .mk fun v => by
    simp only [blueprint,booleanShape]
    split_ifs <;> simp_all <;> tauto
  all_defined := .mk fun v => by simp [blueprint]
  exs_defined := .mk fun v => by
    simp only [blueprint,existentialShape]
    split_ifs <;> simp_all

end PrefixShape

noncomputable def prefixShape (L : Language) [L.Encodable] [L.LORDefinable] (p : V) : V :=
  PrefixShape.construction.result L 0 p

noncomputable def prefixShapeGraph (L : Language) [L.Encodable] [L.LORDefinable] :
    𝚺ᴬ₁.Semisentence 2 := (PrefixShape.blueprint.result L).rew (Rew.subst ![#0,‘0’,#1])

instance prefixShape_defined : 𝚺ᴬ₁-Function₁[V] prefixShape L via prefixShapeGraph L :=
  .mk fun v => by
    simpa [prefixShape,prefixShapeGraph,Matrix.comp_vecCons',Matrix.constant_eq_singleton]
      using! PrefixShape.construction.result_defined.defined ![v 0,0,v 1]

instance prefixShape_definable : 𝚺ᴬ₁-Function₁[V] prefixShape L := prefixShape_defined.to_definable

instance prefixShape_definable' (Γ m) : Γᴬ_[m+1]-Function₁[V] prefixShape L :=
  .of_sigmaOne prefixShape_definable

@[simp] theorem prefixShape_rel {k r v : V} (hr : L.IsRel k r) (hv : IsUTermVec L k v) :
    prefixShape L (^rel k r v) = 0 := by
  simp [prefixShape,hr,hv,PrefixShape.construction]

@[simp] theorem prefixShape_nrel {k r v : V} (hr : L.IsRel k r) (hv : IsUTermVec L k v) :
    prefixShape L (^nrel k r v) = 0 := by
  simp [prefixShape,hr,hv,PrefixShape.construction]

@[simp] theorem prefixShape_verum : prefixShape L (^⊤ : V) = 0 := by
  simp [prefixShape,PrefixShape.construction]

@[simp] theorem prefixShape_falsum : prefixShape L (^⊥ : V) = 0 := by
  simp [prefixShape,PrefixShape.construction]

@[simp] theorem prefixShape_and {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    prefixShape L (p ^⋏ q) = booleanShape (prefixShape L p) (prefixShape L q) := by
  simp [prefixShape,hp,hq,PrefixShape.construction]

@[simp] theorem prefixShape_or {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    prefixShape L (p ^⋎ q) = booleanShape (prefixShape L p) (prefixShape L q) := by
  simp [prefixShape,hp,hq,PrefixShape.construction]

@[simp] theorem prefixShape_all {p : V} (hp : IsUFormula L p) :
    prefixShape L (^∀ p) = 2 := by
  simp [prefixShape,hp,PrefixShape.construction]

@[simp] theorem prefixShape_exs {p : V} (hp : IsUFormula L p) :
    prefixShape L (^∃ p) = existentialShape (prefixShape L p) := by
  simp [prefixShape,hp,PrefixShape.construction]

def IsQuantifierFree (L : Language) [L.Encodable] [L.LORDefinable] (p : V) : Prop :=
  prefixShape L p = 0

def IsExistentialPrefix (L : Language) [L.Encodable] [L.LORDefinable] (p : V) : Prop :=
  prefixShape L p < 2

theorem quantifierFree_defined : ℒₒᵣ-predicate (IsQuantifierFree (V := V) L) := by
  unfold IsQuantifierFree
  definability

theorem existentialPrefix_defined : ℒₒᵣ-predicate (IsExistentialPrefix (V := V) L) := by
  unfold IsExistentialPrefix
  definability

theorem IsQuantifierFree.existential {p : V} (h : IsQuantifierFree L p) :
    IsExistentialPrefix L p := by
  change prefixShape L p = 0 at h
  change prefixShape L p < 2
  rw [h]
  norm_num

theorem quantifierFree_neg {p : V} (hp : IsUFormula L p) :
    IsQuantifierFree L (neg L p) ↔ IsQuantifierFree L p := by
  unfold IsQuantifierFree
  apply IsUFormula.ISigma1.sigma1_succ_induction (L := L) (p := p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro k r v hr hv; simp [hr,hv]
  · intro k r v hr hv; simp [hr,hv]
  · simp
  · simp
  · intro p q hp hq ihp ihq; simp [hp,hq,ihp,ihq]
  · intro p q hp hq ihp ihq; simp [hp,hq,ihp,ihq]
  · intro p hp _; simp [hp]
  · intro p hp _; simp [hp]

theorem prefix_and {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    IsExistentialPrefix L (p ^⋏ q) ↔ IsQuantifierFree L p ∧ IsQuantifierFree L q := by
  simp [IsExistentialPrefix,IsQuantifierFree,hp,hq]

theorem quantifierFree_and {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    IsQuantifierFree L (p ^⋏ q) ↔ IsQuantifierFree L p ∧ IsQuantifierFree L q := by
  simp [IsQuantifierFree,hp,hq]

theorem quantifierFree_or {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    IsQuantifierFree L (p ^⋎ q) ↔ IsQuantifierFree L p ∧ IsQuantifierFree L q := by
  simp [IsQuantifierFree,hp,hq]

theorem prefix_or {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    IsExistentialPrefix L (p ^⋎ q) ↔ IsQuantifierFree L p ∧ IsQuantifierFree L q := by
  simp [IsExistentialPrefix,IsQuantifierFree,hp,hq]

theorem not_prefix_all {p : V} (hp : IsUFormula L p) : ¬IsExistentialPrefix L (^∀ p) := by
  simp [IsExistentialPrefix,hp]

theorem prefix_exs {p : V} (hp : IsUFormula L p) :
    IsExistentialPrefix L (^∃ p) ↔ IsExistentialPrefix L p := by
  simp [IsExistentialPrefix,hp]

theorem prefix_and_neg_quantifierFree {p : V} (hp : IsUFormula L p)
    (positive : IsExistentialPrefix L p) (negative : IsExistentialPrefix L (neg L p)) :
    IsQuantifierFree L p := by
  suffices ∀ p : V, IsUFormula L p → IsExistentialPrefix L p →
      IsExistentialPrefix L (neg L p) → IsQuantifierFree L p from this p hp positive negative
  intro p
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · unfold IsExistentialPrefix IsQuantifierFree
    definability
  · intro k r v hr hv; simp [IsQuantifierFree,hr,hv]
  · intro k r v hr hv; simp [IsQuantifierFree,hr,hv]
  · simp [IsQuantifierFree]
  · simp [IsQuantifierFree]
  · intro p q hp hq _ _ h _
    simpa [IsQuantifierFree,hp,hq] using (prefix_and hp hq).mp h
  · intro p q hp hq _ _ h _
    simpa [IsQuantifierFree,hp,hq] using (prefix_or hp hq).mp h
  · intro p hp _ h _; exact (not_prefix_all hp h).elim
  · intro p hp _ _ h
    rw [neg_ex hp] at h
    exact (not_prefix_all hp.neg h).elim

end OpenTuring.FirstOrder.InternalHerbrand
