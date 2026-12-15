module
public import OpenTuring.FirstOrder.InternalPropositional.Atoms
public import OpenTuring.FirstOrder.InternalLogicalRecursion

/-! The existing internal formula recursor extends an atomic assignment over
all Boolean connectives. It is total on codes and preserves negation. Proof
transport uses its quantifier-free fragment. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalPropositional
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {S T : Language} [S.Encodable] [S.LORDefinable] [T.Encodable] [T.LORDefinable]

namespace Formulas

noncomputable abbrev blueprint (Target : Language) [Target.Encodable] [Target.LORDefinable]
    (atomGraph : 𝚺ᴬ₁.Semisentence 4) : UformulaRec1.Blueprint :=
  InternalLogicalRecursion.blueprint Target atomGraph

noncomputable def construction (a : AtomAssignment S T V) :
    UformulaRec1.Construction V (blueprint T a.graph) :=
  InternalLogicalRecursion.construction a.graph a.value a.defined

end Formulas

namespace AtomAssignment

noncomputable def formula (a : AtomAssignment S T V) (p : V) : V :=
  (Formulas.construction a).result S 0 p

noncomputable def formulaGraph (a : AtomAssignment S T V) : 𝚺ᴬ₁.Semisentence 2 :=
  ((Formulas.blueprint T a.graph).result S).rew (Rew.subst ![#0,‘0’,#1])

instance formula_defined (a : AtomAssignment S T V) :
    𝚺ᴬ₁-Function₁ a.formula via a.formulaGraph :=
  InternalLogicalRecursion.formula_defined S T a.defined

instance formula_definable (a : AtomAssignment S T V) : 𝚺ᴬ₁-Function₁ a.formula :=
  (formula_defined a).to_definable

instance formula_definable' (a : AtomAssignment S T V) (Γ n) :
    Γᴬ_[n+1]-Function₁ a.formula := (formula_definable a).of_sigmaOne

variable (a : AtomAssignment S T V)

theorem formula_rel {k r v : V} (hr : S.IsRel k r) (hv : IsUTermVec S k v) :
    a.formula (^rel k r v) = a.value k r v :=
  InternalLogicalRecursion.formula_rel S T a.defined hr hv

theorem formula_nrel {k r v : V} (hr : S.IsRel k r) (hv : IsUTermVec S k v) :
    a.formula (^nrel k r v) = neg T (a.value k r v) :=
  InternalLogicalRecursion.formula_nrel S T a.defined hr hv

@[simp] theorem formula_verum : a.formula (^⊤ : V) = ^⊤ :=
  InternalLogicalRecursion.formula_verum S T a.defined

@[simp] theorem formula_falsum : a.formula (^⊥ : V) = ^⊥ :=
  InternalLogicalRecursion.formula_falsum S T a.defined

theorem formula_and {p q : V} (hp : IsUFormula S p) (hq : IsUFormula S q) :
    a.formula (p ^⋏ q) = a.formula p ^⋏ a.formula q :=
  InternalLogicalRecursion.formula_and S T a.defined hp hq

theorem formula_or {p q : V} (hp : IsUFormula S p) (hq : IsUFormula S q) :
    a.formula (p ^⋎ q) = a.formula p ^⋎ a.formula q :=
  InternalLogicalRecursion.formula_or S T a.defined hp hq

theorem formula_all {p : V} (hp : IsUFormula S p) : a.formula (^∀ p) = ^∀ (a.formula p) :=
  InternalLogicalRecursion.formula_all S T a.defined hp

theorem formula_exs {p : V} (hp : IsUFormula S p) : a.formula (^∃ p) = ^∃ (a.formula p) :=
  InternalLogicalRecursion.formula_exs S T a.defined hp

theorem formula_formed {p : V} : IsUFormula S p → IsFormula T (a.formula p) := by
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · definability
  · intro k r v hr hv
    rw [a.formula_rel hr hv]
    exact a.formed hr hv
  · intro k r v hr hv
    rw [a.formula_nrel hr hv]
    exact (a.formed hr hv).neg
  · simp
  · simp
  · intro p q hp hq ihp ihq
    rw [a.formula_and hp hq]
    exact IsSemiformula.and.mpr ⟨ihp,ihq⟩
  · intro p q hp hq ihp ihq
    rw [a.formula_or hp hq]
    exact IsSemiformula.or.mpr ⟨ihp,ihq⟩
  · intro p hp ih
    rw [a.formula_all hp]
    exact IsSemiformula.all.mpr ⟨ih.isUFormula,le_trans ih.bv_le (by simp)⟩
  · intro p hp ih
    rw [a.formula_exs hp]
    exact IsSemiformula.exs.mpr ⟨ih.isUFormula,le_trans ih.bv_le (by simp)⟩

theorem formula_neg {p : V} :
    IsUFormula S p → a.formula (neg S p) = neg T (a.formula p) :=
  InternalLogicalRecursion.formula_neg S T a.defined (fun hp => (a.formula_formed hp).isUFormula)

theorem formula_shift (stable : a.ShiftInvariant) {p : V} :
    IsUFormula S p → a.formula (shift S p) = a.formula p := by
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · definability
  · intro k r v hr hv
    simp [hr,hv,a.formula_rel,stable k r v hr hv]
  · intro k r v hr hv
    simp [hr,hv,a.formula_nrel,stable k r v hr hv]
  · simp
  · simp
  · intro p q hp hq ihp ihq; simp [hp,hq,a.formula_and,ihp,ihq]
  · intro p q hp hq ihp ihq; simp [hp,hq,a.formula_or,ihp,ihq]
  · intro p hp ih; simp [hp,a.formula_all,ih]
  · intro p hp ih; simp [hp,a.formula_exs,ih]

end AtomAssignment
end OpenTuring.FirstOrder.InternalPropositional
