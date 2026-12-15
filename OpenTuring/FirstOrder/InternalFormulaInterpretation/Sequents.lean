module
public import OpenTuring.FirstOrder.InternalFormulaInterpretation.Rewriting

/-! The actual internally finite image of a sequent under a relational
formula interpretation, with the structural laws used by proof transport. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalFormulaInterpretation.Templates

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {S T : Language} [S.Encodable] [S.LORDefinable] [T.Encodable] [T.LORDefinable]

noncomputable def sequent (templates : Templates S T V) (s : V) : V := hfsImage templates.formula s

noncomputable def sequentGraph (templates : Templates S T V) : 𝚺ᴬ₁.Semisentence 2 :=
  hfsImage.graph templates.formulaGraph

instance sequent_defined (templates : Templates S T V) :
    𝚺ᴬ₁-Function₁ templates.sequent via templates.sequentGraph :=
  hfsImage.defined templates.formula templates.formulaGraph

instance sequent_definable (templates : Templates S T V) : 𝚺ᴬ₁-Function₁ templates.sequent :=
  (sequent_defined templates).to_definable

instance sequent_definable' (templates : Templates S T V) (Γ n) :
    Γᴬ_[n+1]-Function₁ templates.sequent := (sequent_definable templates).of_sigmaOne

variable (templates : Templates S T V)

theorem mem_sequent {s p : V} :
    p ∈ templates.sequent s ↔ ∃ q ∈ s, p = templates.formula q := mem_hfsImage_iff

theorem member {s p : V} (mem : p ∈ s) : templates.formula p ∈ templates.sequent s :=
  templates.mem_sequent.mpr ⟨p,mem,rfl⟩

@[simp] theorem sequent_insert (p s : V) :
    templates.sequent (insert p s) = insert (templates.formula p) (templates.sequent s) :=
  mem_hfsImage_insert

@[simp] theorem sequent_empty : templates.sequent (∅ : V) = ∅ := hfsImage_empty

@[simp] theorem sequent_singleton (p : V) :
    templates.sequent ({p} : V) = {templates.formula p} := by
  apply mem_ext
  intro q
  simp only [templates.mem_sequent,mem_singleton_iff,exists_eq_left]

theorem sequent_mono {s t : V} (sub : s ⊆ t) : templates.sequent s ⊆ templates.sequent t :=
  hfsImage_subset_of_subset sub

variable [RelationalLanguage S V]

theorem sequent_formed {s : V} (formed : IsFormulaSet S s) :
    IsFormulaSet T (templates.sequent s) := by
  intro p mem
  obtain ⟨q,hq,rfl⟩ := templates.mem_sequent.mp mem
  exact templates.formula_formed (formed q hq)

theorem sequent_shift {s : V} (formed : IsFormulaSet S s) :
    templates.sequent (setShift S s) = setShift T (templates.sequent s) := by
  apply mem_ext
  intro p
  constructor
  · intro member
    obtain ⟨q,hq,rfl⟩ := templates.mem_sequent.mp member
    obtain ⟨r,hr,rfl⟩ := mem_setShift_iff.mp hq
    rw [templates.formula_shift (formed r hr).isUFormula]
    exact shift_mem_setShift (templates.member hr)
  · intro member
    obtain ⟨q,hq,rfl⟩ := mem_setShift_iff.mp member
    obtain ⟨r,hr,rfl⟩ := templates.mem_sequent.mp hq
    exact templates.mem_sequent.mpr ⟨shift S r,shift_mem_setShift hr,
      (templates.formula_shift (formed r hr).isUFormula).symm⟩

end OpenTuring.FirstOrder.InternalFormulaInterpretation.Templates
