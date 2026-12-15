module
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions

/-! A shared internal logical recursion. An arbitrary arithmetic graph reads
atomic formulas; the eight logical clauses extend it over actual formula
codes. Scope and semantic laws belong to the callers that supply the atoms. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalLogicalRecursion
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {S : Language} [S.Encodable] [S.LORDefinable]
variable {T : Language} [T.Encodable] [T.LORDefinable]

noncomputable def blueprint (Target : Language) [Target.Encodable] [Target.LORDefinable]
    (atomGraph : 𝚺ᴬ₁.Semisentence 4) : UformulaRec1.Blueprint where
  rel := .mkSigma “y parameter arity symbol arguments. !atomGraph y arity symbol arguments”
  nrel := .mkSigma “y parameter arity symbol arguments.
    ∃ a, !atomGraph a arity symbol arguments ∧ !(negGraph Target) y a”
  verum := .mkSigma “y parameter. !qqVerumDef y”
  falsum := .mkSigma “y parameter. !qqFalsumDef y”
  and := .mkSigma “y parameter p q left right. !qqAndDef y left right”
  or := .mkSigma “y parameter p q left right. !qqOrDef y left right”
  all := .mkSigma “y parameter p results. ∃ body, !nthDef body results 0 ∧ !qqAllDef y body”
  exs := .mkSigma “y parameter p results. ∃ body, !nthDef body results 0 ∧ !qqExsDef y body”

/-- Shared logical recursion with an abstract atomic graph. Keeping the graph
abstract also prevents compilation from expanding a concrete substitution
formula while checking the eight fixed logical clauses. -/
noncomputable def construction (graph : 𝚺ᴬ₁.Semisentence 4)
    (value : V → V → V → V) (defined : 𝚺ᴬ₁-Function₃ value via graph) :
    UformulaRec1.Construction V (blueprint T graph) where
  rel _ := value
  nrel _ arity symbol arguments := neg T (value arity symbol arguments)
  verum _ := ^⊤
  falsum _ := ^⊥
  and _ _ _ left right := left ^⋏ right
  or _ _ _ left right := left ^⋎ right
  all _ _ results := ^∀ results.[0]
  exs _ _ results := ^∃ results.[0]
  rel_defined := .mk fun v => by
    simp [blueprint]
  nrel_defined := .mk fun v => by
    have atom (x : V) := defined.defined ![x,v 2,v 3,v 4]
    simp only [Matrix.cons_val_zero] at atom
    simp [blueprint,atom]
  verum_defined := .mk fun v => by simp [blueprint]
  falsum_defined := .mk fun v => by simp [blueprint]
  and_defined := .mk fun v => by simp [blueprint]
  or_defined := .mk fun v => by simp [blueprint]
  all_defined := .mk fun v => by simp [blueprint]
  exs_defined := .mk fun v => by simp [blueprint]

variable (S T)
variable {graph : 𝚺ᴬ₁.Semisentence 4} {value : V → V → V → V}
variable (h : 𝚺ᴬ₁-Function₃ value via graph)

/-- Extend a definable atomic reading over coded formulas at parameter zero. -/
noncomputable def formula : V → V := (construction (T := T) graph value h).result S 0

theorem formula_defined : 𝚺ᴬ₁-Function₁ (formula S T h) via
    (((blueprint T graph).result S).rew (Rew.subst ![#0,‘0’,#1])) := .mk fun v => by
  simpa [formula, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
    using! (construction (T := T) graph value h).result_defined (L := S) |>.defined ![v 0,0,v 1]

local notation "F" => formula S T h

theorem formula_rel {k r v : V} (hr : S.IsRel k r) (hv : IsUTermVec S k v) :
    F (^rel k r v) = value k r v := by simp [formula, construction, hr, hv]

theorem formula_nrel {k r v : V} (hr : S.IsRel k r) (hv : IsUTermVec S k v) :
    F (^nrel k r v) = neg T (value k r v) := by simp [formula, construction, hr, hv]

theorem formula_verum : F (^⊤ : V) = ^⊤ := by simp [formula, construction]

theorem formula_falsum : F (^⊥ : V) = ^⊥ := by simp [formula, construction]

theorem formula_and {p q : V} (hp : IsUFormula S p) (hq : IsUFormula S q) :
    F (p ^⋏ q) = F p ^⋏ F q := by simp [formula, construction, hp, hq]

theorem formula_or {p q : V} (hp : IsUFormula S p) (hq : IsUFormula S q) :
    F (p ^⋎ q) = F p ^⋎ F q := by simp [formula, construction, hp, hq]

theorem formula_all {p : V} (hp : IsUFormula S p) :
    F (^∀ p) = ^∀ (F p) := by simp [formula, construction, hp]

theorem formula_exs {p : V} (hp : IsUFormula S p) :
    F (^∃ p) = ^∃ (F p) := by simp [formula, construction, hp]

/-- Negation commutes with the reading. Target outputs need only be well-formed
unscoped formulas, not sentences or translations at a prescribed scope. -/
theorem formula_neg (formed : ∀ {p}, IsUFormula S p → IsUFormula T (F p))
    {p : V} (hp : IsUFormula S p) : F (neg S p) = neg T (F p) := by
  have : 𝚺ᴬ₁-Function₁ F := (formula_defined S T h).to_definable
  refine IsUFormula.ISigma1.sigma1_succ_induction
    (P := fun p => F (neg S p) = neg T (F p)) (by definability) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p hp
  · intro k r v hr hv
    simp [hr, hv, formula_rel, formula_nrel]
  · intro k r v hr hv
    have atom := formed (IsUFormula.rel.mpr ⟨hr, hv⟩)
    rw [formula_rel S T h hr hv] at atom
    simp [hr, hv, formula_rel, formula_nrel, atom]
  · simp [formula_verum, formula_falsum]
  · simp [formula_verum, formula_falsum]
  · intro a b ha hb ia ib
    simp [ha, hb, formula_and, formula_or, ia, ib, formed ha, formed hb]
  · intro a b ha hb ia ib
    simp [ha, hb, formula_and, formula_or, ia, ib, formed ha, formed hb]
  · intro a ha ia
    simp [ha, formula_all, formula_exs, ia, formed ha]
  · intro a ha ia
    simp [ha, formula_all, formula_exs, ia, formed ha]

end OpenTuring.FirstOrder.InternalLogicalRecursion
