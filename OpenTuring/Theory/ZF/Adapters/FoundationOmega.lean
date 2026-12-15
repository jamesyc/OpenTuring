module
public import OpenTuring.Arithmetic.OmegaZF
public import OpenTuring.Arithmetic.OmegaReading
public import OpenTuring.Theory.ZF.Foundation.Models.ZF
public import OpenTuring.SetTheory.Omega.Peano
public import OpenTuring.SetTheory.Omega.TotalInterpretation
public import OpenTuring.SetTheory.Arithmetic.Interpretation

open OpenTuring.Logic.Membership

@[expose] public section

namespace OpenTuring.OmegaInterpretation

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder (DirectTranslation)
open OpenTuring.Logic.FirstOrder.Expanded (GuardedArithmeticModel OmegaDomain)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The shared membership reading identifies omega in the original set model. -/
theorem foundationOmega_spec : OpenTuring.SetTheory.Arithmetic.Omega (fun x y : V => x ∈ y) (ω : V) :=
  (OpenTuring.SetTheory.Arithmetic.omega_iff (ω : V)).mpr rfl

variable (model : OpenTuring.Theory.ZF.Model (fun x y : V => x ∈ y))
include model

/-- The shared source construction can use the Foundation omega set as its witness. -/
noncomputable def foundationOmega :
    OmegaDomain (GuardedArithmeticModel.ofZF model) (inferInstance : Nonempty V) :=
  ⟨ω, foundationOmega_spec⟩

local notation "D" => foundationOmega model
local notation "K" => GuardedArithmeticModel.squareContext (GuardedArithmeticModel.ofZF model) (inferInstance : Nonempty V)
local notation "A" => arithmeticTranslation.Model V

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem foundation_mem : (K).mem = (fun x y : V => x ∈ y) := rfl

theorem foundation_empty : (K).empty = (∅ : V) :=
  mem_ext_iff.mpr (fun x => by
    have absent : ¬x ∈ (K).empty := (K).empty_mem x
    simp [absent])

theorem foundation_succ (x : V) : (K).succ x = succ x := by
  apply mem_ext_iff.mpr
  intro z
  rw [mem_succ_iff, or_comm]
  exact (K).mem_succ x z

omit model in
/-- Reuse the shared relational arithmetic interpretation in the same ZF model. -/
theorem foundation_add (a b : V) (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) :
    OpenTuring.SetTheory.Arithmetic.Add (fun x y : V => x ∈ y) a b (add a b) :=
  (OpenTuring.SetTheory.Arithmetic.add_iff a b _).mpr ⟨ha, hb, rfl⟩

omit model in
theorem foundation_mul (a b : V) (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) :
    OpenTuring.SetTheory.Arithmetic.Mul (fun x y : V => x ∈ y) a b (mul a b) :=
  (OpenTuring.SetTheory.Arithmetic.mul_iff a b _).mpr ⟨ha, hb, rfl⟩


noncomputable def foundationOmegaEquiv : (D).Points ≃ A where
  toFun x := ⟨x.val, Total.dom_of_mem x.property⟩
  invFun x := ⟨x.val, model_mem_omega x⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem foundationOmega_structure :
    Tarski.Structure.ofEquiv (L := ℒₒᵣ) (foundationOmegaEquiv model) =
      Arithmetic.standardModel A := by
  apply Tarski.Structure.ext
  · funext k f v
    apply DirectTranslation.Model.ext
    cases f
    · change (K).empty = (0 : A).val
      rw [val_zero, foundation_empty model, zero_def]
    · change (K).succ (K).empty = (1 : A).val
      rw [val_one, foundation_succ model, foundation_empty model]
      rfl
    · change (((foundationOmegaEquiv model).symm (v 0) +
        (foundationOmegaEquiv model).symm (v 1)) : (D).Points).val = (v 0 + v 1).val
      rw [val_add]
      exact (((D).add_result _ _ _).mp
        (foundation_add _ _ (model_mem_omega (v 0)) (model_mem_omega (v 1)))).symm
    · change (((foundationOmegaEquiv model).symm (v 0) *
        (foundationOmegaEquiv model).symm (v 1)) : (D).Points).val = (v 0 * v 1).val
      rw [val_mul]
      exact (((D).mul_result _ _ _).mp
        (foundation_mul _ _ (model_mem_omega (v 0)) (model_mem_omega (v 1)))).symm
  · funext k r v
    apply propext
    cases r
    · exact ⟨fun h => (foundationOmegaEquiv model).symm.injective h, congrArg (foundationOmegaEquiv model).symm⟩
    · exact (lt_iff_mem (v 0) (v 1)).symm

theorem foundationOmega_eval (σ : FFL.FirstOrder.Sentence ℒₒᵣ) :
    σ.Evalb (![] : Fin 0 → (D).Points) ↔ A↓[ℒₒᵣ] ⊧ σ := by
  have sem := Tarski.Structure.eval_ofEquiv_iff (foundationOmegaEquiv model)
    (b := (![] : Fin 0 → A)) (f := _root_.Empty.elim) (φ := σ)
  rw [foundationOmega_structure model] at sem
  simpa only [models_iff, Matrix.empty_eq, Empty.eq_elim] using sem.symm

end OpenTuring.OmegaInterpretation
