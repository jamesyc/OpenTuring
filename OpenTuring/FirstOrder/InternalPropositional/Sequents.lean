module
public import OpenTuring.FirstOrder.InternalPropositional.Formulas
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic

/-! Actual internally finite sequent images under propositional substitution. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalPropositional.AtomAssignment
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {S T : Language} [S.Encodable] [S.LORDefinable] [T.Encodable] [T.LORDefinable]

noncomputable def sequent (a : AtomAssignment S T V) (s : V) : V := hfsImage a.formula s

noncomputable def sequentGraph (a : AtomAssignment S T V) : 𝚺ᴬ₁.Semisentence 2 :=
  hfsImage.graph a.formulaGraph

instance sequent_defined (a : AtomAssignment S T V) :
    𝚺ᴬ₁-Function₁ a.sequent via a.sequentGraph := hfsImage.defined a.formula a.formulaGraph

instance sequent_definable (a : AtomAssignment S T V) : 𝚺ᴬ₁-Function₁ a.sequent :=
  (sequent_defined a).to_definable

instance sequent_definable' (a : AtomAssignment S T V) (Γ n) :
    Γᴬ_[n+1]-Function₁ a.sequent := (sequent_definable a).of_sigmaOne

variable (a : AtomAssignment S T V)

theorem mem_sequent {s p : V} : p ∈ a.sequent s ↔ ∃ q ∈ s, p = a.formula q := mem_hfsImage_iff

theorem member {s p : V} (mem : p ∈ s) : a.formula p ∈ a.sequent s :=
  a.mem_sequent.mpr ⟨p,mem,rfl⟩

theorem sequent_formed {s : V} (formed : IsFormulaSet S s) : IsFormulaSet T (a.sequent s) := by
  intro p mem
  obtain ⟨q,hq,rfl⟩ := a.mem_sequent.mp mem
  exact a.formula_formed (formed q hq).isUFormula

@[simp] theorem sequent_insert (p s : V) :
    a.sequent (insert p s) = insert (a.formula p) (a.sequent s) := mem_hfsImage_insert

@[simp] theorem sequent_empty : a.sequent (∅ : V) = ∅ := hfsImage_empty

theorem sequent_mono {s t : V} (sub : s ⊆ t) : a.sequent s ⊆ a.sequent t :=
  hfsImage_subset_of_subset sub

theorem sequent_shift (stable : a.ShiftInvariant) {s : V} (formed : IsFormulaSet S s) :
    a.sequent (setShift S s) = a.sequent s := by
  apply mem_ext
  intro p
  constructor
  · intro member
    obtain ⟨q,hq,rfl⟩ := a.mem_sequent.mp member
    obtain ⟨r,hr,rfl⟩ := mem_setShift_iff.mp hq
    rw [a.formula_shift stable (formed r hr).isUFormula]
    exact a.member hr
  · intro member
    obtain ⟨q,hq,rfl⟩ := a.mem_sequent.mp member
    exact a.mem_sequent.mpr ⟨shift S q,shift_mem_setShift hq,
      (a.formula_shift stable (formed q hq).isUFormula).symm⟩

end OpenTuring.FirstOrder.InternalPropositional.AtomAssignment
