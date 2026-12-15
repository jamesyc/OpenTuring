module
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions

/-! Internal Boolean evaluation from a finite table of atomic keys. An
arithmetic key function can ground free parameters before indexing the table.
Only the quantifier-free fragment receives a soundness theorem. Values at
quantifiers merely make the recursion total and compatible with negation. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalBooleanEvaluation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
attribute [local instance] Classical.propDecidable

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

structure AtomicKey (L : Language) [L.Encodable] [L.LORDefinable]
    (V : Type*) [ORingStructure V] where
  key : V → V → V → V
  graph : 𝚺ᴬ₁.Semisentence 4
  defined : 𝚺ᴬ₁-Function₃ key via graph

noncomputable def bitNot (value : V) : V := if value = 1 then 0 else 1
noncomputable def bitAnd (left right : V) : V := if left = 1 ∧ right = 1 then 1 else 0
noncomputable def bitOr (left right : V) : V := if left = 1 ∨ right = 1 then 1 else 0

@[simp] theorem bitNot_one : bitNot (1 : V) = 0 := by simp [bitNot]
@[simp] theorem bitNot_zero : bitNot (0 : V) = 1 := by simp [bitNot]
@[simp] theorem bitAnd_one_iff (left right : V) :
    bitAnd left right = 1 ↔ left = 1 ∧ right = 1 := by
  classical
  simp [bitAnd]
@[simp] theorem bitOr_one_iff (left right : V) :
    bitOr left right = 1 ↔ left = 1 ∨ right = 1 := by
  classical
  by_cases l : left = 1 <;> by_cases r : right = 1 <;> simp [bitOr,l,r]
@[simp] theorem bitNot_one_iff (value : V) : bitNot value = 1 ↔ value ≠ 1 := by
  classical
  simp [bitNot]

noncomputable def blueprint (keyGraph : 𝚺ᴬ₁.Semisentence 4) : UformulaRec1.Blueprint where
  rel := .mkSigma “y table k r ts. ∃ key, !keyGraph key k r ts ∧
    ((key ∈ table ∧ y = 1) ∨ (key ∉ table ∧ y = 0))”
  nrel := .mkSigma “y table k r ts. ∃ key, !keyGraph key k r ts ∧
    ((key ∈ table ∧ y = 0) ∨ (key ∉ table ∧ y = 1))”
  verum := .mkSigma “y table. y = 1”
  falsum := .mkSigma “y table. y = 0”
  and := .mkSigma “y table p q left right.
    (left = 1 ∧ right = 1 ∧ y = 1) ∨ ((left ≠ 1 ∨ right ≠ 1) ∧ y = 0)”
  or := .mkSigma “y table p q left right.
    ((left = 1 ∨ right = 1) ∧ y = 1) ∨ (left ≠ 1 ∧ right ≠ 1 ∧ y = 0)”
  all := .mkSigma “y table p results. y = 0”
  exs := .mkSigma “y table p results. y = 1”

noncomputable def construction (graph : 𝚺ᴬ₁.Semisentence 4)
    (key : V → V → V → V) (defined : 𝚺ᴬ₁-Function₃ key via graph) :
    UformulaRec1.Construction V (blueprint graph) where
  rel table k r ts := if key k r ts ∈ table then 1 else 0
  nrel table k r ts := if key k r ts ∈ table then 0 else 1
  verum _ := 1
  falsum _ := 0
  and _ _ _ := bitAnd
  or _ _ _ := bitOr
  all _ _ _ := 0
  exs _ _ _ := 1
  rel_defined := .mk fun v => by
    classical
    simp [blueprint,defined.iff]
    split_ifs <;> simp_all
  nrel_defined := .mk fun v => by
    classical
    simp [blueprint,defined.iff]
    split_ifs <;> simp_all
  verum_defined := .mk fun v => by simp [blueprint]
  falsum_defined := .mk fun v => by simp [blueprint]
  and_defined := .mk fun v => by
    classical
    by_cases left : v 4 = 1 <;> by_cases right : v 5 = 1 <;>
      simp [blueprint,bitAnd,left,right]
  or_defined := .mk fun v => by
    classical
    by_cases left : v 4 = 1 <;> by_cases right : v 5 = 1 <;>
      simp [blueprint,bitOr,left,right]
  all_defined := .mk fun v => by simp [blueprint]
  exs_defined := .mk fun v => by simp [blueprint]

namespace AtomicKey
variable (a : AtomicKey L V)

instance key_definable : 𝚺ᴬ₁-Function₃ a.key := a.defined.to_definable
instance key_definable' (Γ n) : Γᴬ_[n+1]-Function₃ a.key := (key_definable a).of_sigmaOne

noncomputable def eval (table formula : V) : V :=
  (construction a.graph a.key a.defined).result L table formula

noncomputable def evalGraph : 𝚺ᴬ₁.Semisentence 3 := (blueprint a.graph).result L

instance eval_defined : 𝚺ᴬ₁-Function₂ a.eval via a.evalGraph :=
  (construction a.graph a.key a.defined).result_defined
instance eval_definable : 𝚺ᴬ₁-Function₂ a.eval := (eval_defined a).to_definable
instance eval_definable' (Γ n) : Γᴬ_[n+1]-Function₂ a.eval := (eval_definable a).of_sigmaOne

def ShiftInvariant : Prop := ∀ arity symbol arguments,
  L.IsRel arity symbol → IsUTermVec L arity arguments →
    a.key arity symbol (termShiftVec L arity arguments) = a.key arity symbol arguments

variable (table : V)

theorem eval_rel {k r ts : V} (hr : L.IsRel k r) (ht : IsUTermVec L k ts) :
    a.eval table (^rel k r ts) = if a.key k r ts ∈ table then 1 else 0 := by
  classical
  simp [eval,construction,hr,ht]

theorem eval_nrel {k r ts : V} (hr : L.IsRel k r) (ht : IsUTermVec L k ts) :
    a.eval table (^nrel k r ts) = if a.key k r ts ∈ table then 0 else 1 := by
  classical
  simp [eval,construction,hr,ht]

@[simp] theorem eval_verum : a.eval table (^⊤ : V) = 1 := by simp [eval,construction]
@[simp] theorem eval_falsum : a.eval table (^⊥ : V) = 0 := by simp [eval,construction]

theorem eval_and {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    a.eval table (p ^⋏ q) = bitAnd (a.eval table p) (a.eval table q) := by
  simp [eval,construction,hp,hq]

theorem eval_or {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    a.eval table (p ^⋎ q) = bitOr (a.eval table p) (a.eval table q) := by
  simp [eval,construction,hp,hq]

theorem eval_all {p : V} (hp : IsUFormula L p) : a.eval table (^∀ p) = 0 := by
  simp [eval,construction,hp]

theorem eval_exs {p : V} (hp : IsUFormula L p) : a.eval table (^∃ p) = 1 := by
  simp [eval,construction,hp]

end AtomicKey
end OpenTuring.FirstOrder.InternalBooleanEvaluation
