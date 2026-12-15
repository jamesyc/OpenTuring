module
public import OpenTuring.FirstOrder.InternalFreeSubstitution.TermLaws
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions

/-! # Free-parameter substitution in internal formulas

The term environment contains no bound variables. The existing formula
recursor therefore carries it unchanged below each quantifier.
-/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalFreeSubstitution
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

namespace Formulas

def blueprint (vectorGraph : 𝚺ᴬ₁.Semisentence 5) : UformulaRec1.Blueprint where
  rel := .mkSigma “y parameter k R v. ∃ values offset transformed,
    !pi₁Def values parameter ∧ !pi₂Def offset parameter ∧
    !vectorGraph transformed k values offset v ∧ !qqRelDef y k R transformed”
  nrel := .mkSigma “y parameter k R v. ∃ values offset transformed,
    !pi₁Def values parameter ∧ !pi₂Def offset parameter ∧
    !vectorGraph transformed k values offset v ∧ !qqNRelDef y k R transformed”
  verum := .mkSigma “y parameter. !qqVerumDef y”
  falsum := .mkSigma “y parameter. !qqFalsumDef y”
  and := .mkSigma “y parameter p q resultP resultQ. !qqAndDef y resultP resultQ”
  or := .mkSigma “y parameter p q resultP resultQ. !qqOrDef y resultP resultQ”
  all := .mkSigma “y parameter p results. ∃ result, !nthDef result results 0 ∧ !qqAllDef y result”
  exs := .mkSigma “y parameter p results. ∃ result, !nthDef result results 0 ∧ !qqExsDef y result”

noncomputable def construction (vectorGraph : 𝚺ᴬ₁.Semisentence 5)
    (transform : V → V → V → V → V) (defined : 𝚺ᴬ₁-Function₄ transform via vectorGraph) :
    UformulaRec1.Construction V (blueprint vectorGraph) where
  rel parameter k R v := ^rel k R (transform k (π₁ parameter) (π₂ parameter) v)
  nrel parameter k R v := ^nrel k R (transform k (π₁ parameter) (π₂ parameter) v)
  verum _ := ^⊤
  falsum _ := ^⊥
  and _ _ _ resultP resultQ := resultP ^⋏ resultQ
  or _ _ _ resultP resultQ := resultP ^⋎ resultQ
  all _ _ results := ^∀ results.[0]
  exs _ _ results := ^∃ results.[0]
  rel_defined := .mk fun v => by simp [blueprint,defined.iff]
  nrel_defined := .mk fun v => by simp [blueprint,defined.iff]
  verum_defined := .mk fun v => by simp [blueprint]
  falsum_defined := .mk fun v => by simp [blueprint]
  and_defined := .mk fun v => by simp [blueprint]
  or_defined := .mk fun v => by simp [blueprint]
  all_defined := .mk fun v => by simp [blueprint]
  exs_defined := .mk fun v => by simp [blueprint]

def pairInputGraph (graph : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y values offset p. ∃ parameter, !pairDef parameter values offset ∧ !graph y parameter p”

theorem pairInput_defined (graph : 𝚺ᴬ₁.Semisentence 3) (f : V → V → V)
    (defined : 𝚺ᴬ₁-Function₂ f via graph) :
    𝚺ᴬ₁-Function₃ (fun values offset p => f ⟪values,offset⟫ p) via pairInputGraph graph :=
  .mk fun v => by simp [pairInputGraph,defined.iff]

end Formulas

variable (L) in
noncomputable def formula (values offset p : V) : V :=
  (Formulas.construction (termsGraph L) (terms L) terms_defined).result L ⟪values,offset⟫ p

variable (L) in
noncomputable def formulaGraph : 𝚺ᴬ₁.Semisentence 4 :=
  Formulas.pairInputGraph ((Formulas.blueprint (termsGraph L)).result L)

instance formula_defined : 𝚺ᴬ₁-Function₃ (formula L : V → V → V → V) via formulaGraph L :=
  Formulas.pairInput_defined _ _
    (Formulas.construction (termsGraph L) (terms L) terms_defined).result_defined

instance formula_definable : 𝚺ᴬ₁-Function₃ (formula L : V → V → V → V) :=
  formula_defined.to_definable

instance formula_definable' (Γ n) : Γᴬ_[n+1]-Function₃ (formula L : V → V → V → V) :=
  formula_definable.of_sigmaOne

theorem formula_rel (values offset : V) {k R ts : V}
    (symbol : L.IsRel k R) (formed : IsUTermVec L k ts) :
    formula L values offset (^rel k R ts) = ^rel k R (terms L k values offset ts) := by
  simp [formula,Formulas.construction,symbol,formed]

theorem formula_nrel (values offset : V) {k R ts : V}
    (symbol : L.IsRel k R) (formed : IsUTermVec L k ts) :
    formula L values offset (^nrel k R ts) = ^nrel k R (terms L k values offset ts) := by
  simp [formula,Formulas.construction,symbol,formed]

@[simp] theorem formula_verum (values offset : V) : formula L values offset ^⊤ = ^⊤ := by
  simp [formula,Formulas.construction]

@[simp] theorem formula_falsum (values offset : V) : formula L values offset ^⊥ = ^⊥ := by
  simp [formula,Formulas.construction]

theorem formula_and (values offset : V) {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    formula L values offset (p ^⋏ q) = formula L values offset p ^⋏ formula L values offset q := by
  simp [formula,Formulas.construction,hp,hq]

theorem formula_or (values offset : V) {p q : V} (hp : IsUFormula L p) (hq : IsUFormula L q) :
    formula L values offset (p ^⋎ q) = formula L values offset p ^⋎ formula L values offset q := by
  simp [formula,Formulas.construction,hp,hq]

theorem formula_all (values offset : V) {p : V} (formed : IsUFormula L p) :
    formula L values offset (^∀ p) = ^∀ (formula L values offset p) := by
  simp [formula,Formulas.construction,formed]

theorem formula_exs (values offset : V) {p : V} (formed : IsUFormula L p) :
    formula L values offset (^∃ p) = ^∃ (formula L values offset p) := by
  simp [formula,Formulas.construction,formed]

theorem formula_valid {values scope p : V} (environment : IsTermVec L (len values) values)
    (offset : V) (formed : IsSemiformula L scope p) :
    IsSemiformula L scope (formula L values offset p) := by
  apply IsSemiformula.sigma1_structural_induction ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ formed
  · definability
  · intro n k R ts symbol args
    rw [formula_rel _ _ symbol args.isUTerm]
    exact IsSemiformula.rel.mpr ⟨symbol,terms_valid environment offset args⟩
  · intro n k R ts symbol args
    rw [formula_nrel _ _ symbol args.isUTerm]
    exact IsSemiformula.nrel.mpr ⟨symbol,terms_valid environment offset args⟩
  · intro n; simp
  · intro n; simp
  · intro n p q hp hq ihp ihq
    rw [formula_and _ _ hp.isUFormula hq.isUFormula]
    exact IsSemiformula.and.mpr ⟨ihp,ihq⟩
  · intro n p q hp hq ihp ihq
    rw [formula_or _ _ hp.isUFormula hq.isUFormula]
    exact IsSemiformula.or.mpr ⟨ihp,ihq⟩
  · intro n p hp ih
    rw [formula_all _ _ hp.isUFormula]
    simpa using ih
  · intro n p hp ih
    rw [formula_exs _ _ hp.isUFormula]
    simpa using ih

theorem formula_isUFormula {values p : V} (environment : IsTermVec L (len values) values)
    (offset : V) (formed : IsUFormula L p) : IsUFormula L (formula L values offset p) :=
  (formula_valid environment offset formed.isSemiformula).isUFormula

end OpenTuring.FirstOrder.InternalFreeSubstitution
