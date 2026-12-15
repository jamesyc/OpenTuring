module
public import OpenTuring.SetTheory.Omega.ArithmeticReader

/-! Transfer definability from the actual arithmetic structure on a ZF
model's omega to its ambient set universe. The existing canonical retraction
sends nonnumbers to zero. No external enumeration of the model's naturals
is used. The functions may have arbitrary fixed finite arity. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.Omega
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder OpenTuring.OmegaInterpretation
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V

theorem arithmetic_definable {n : Nat} {P : (Fin n → N) → Prop}
    (defined : 𝚺ᴬ₀.Definable P) : Language.Definable ℒₒᵣ P := by
  obtain ⟨formula,reads⟩ := defined
  exact ⟨formula.val,reads⟩

@[simp] theorem natCast_value (number : Nat) : (number : N).val = (number : V) := by
  induction number with
  | zero => exact val_zero
  | succ number induction =>
    rw [Nat.cast_succ,val_add_one,induction]
    exact (num_succ_def number).symm

@[simp] theorem project_value (number : N) : projectOmega number.val = number := by
  apply DirectTranslation.Model.ext
  simp only [projectOmega,dite_eq_left (model_mem_omega number)]

theorem project_value_of_mem {point : V} (inside : point ∈ (ω : V)) :
    (projectOmega point).val = point := by
  simp only [projectOmega,dite_eq_left inside]

theorem projection_defined : ℒₛₑₜ-function₁[V] (fun point => (projectOmega point).val) :=
  numberValue_defines.to_definable

theorem predicate_defined {n : Nat} {P : (Fin n → N) → Prop}
    (defined : Language.Definable ℒₒᵣ P) :
    Language.Definable ℒₛₑₜ (fun inputs : Fin n → V => P (fun i => projectOmega (inputs i))) := by
  obtain ⟨formula,reads⟩ := defined
  let translated : Semiformula ℒₛₑₜ V n :=
    Rew.rewriteMap DirectTranslation.Model.val ▹ arithmeticTranslation.translate formula
  have formulaDefined : Language.Definable ℒₛₑₜ (fun inputs : Fin n → V => translated.Eval inputs id) :=
    ⟨translated,fun _ => Iff.rfl⟩
  have substituted := Language.Definable.substitution
    (f := fun i inputs => (projectOmega (inputs i)).val) formulaDefined
    (fun i => Language.DefinableFunction₁.comp (hF := projection_defined)
      (Language.DefinableFunction.projection i))
  apply substituted.of_iff
  intro inputs
  have semantics := DirectTranslation.Model.eval_translate_iff
    (π := arithmeticTranslation) (M := V) (φ := formula)
    (e := fun i => projectOmega (inputs i)) (ε := id)
  rw [interpreted_structure_eq_standard] at semantics
  simpa only [translated,Semiformula.eval_rewriteMap,id_eq] using
    (semantics.trans (reads (fun i => projectOmega (inputs i)))).symm

noncomputable def liftFunction {n : Nat} (f : (Fin n → N) → N) (inputs : Fin n → V) : V :=
  (f (fun i => projectOmega (inputs i))).val

theorem liftFunction_defined {n : Nat} {f : (Fin n → N) → N}
    (defined : Language.DefinableFunction ℒₒᵣ f) : Language.DefinableFunction ℒₛₑₜ (liftFunction f) := by
  have graph := predicate_defined defined
  have number : Language.Definable ℒₛₑₜ (fun inputs : Fin (n+1) → V => inputs 0 ∈ (ω : V)) := by
    definability
  apply (number.and graph).of_iff
  intro inputs
  change inputs 0 = (f (fun i => projectOmega (inputs i.succ))).val ↔
    inputs 0 ∈ (ω : V) ∧
      projectOmega (inputs 0) = f (fun i => projectOmega (inputs i.succ))
  constructor
  · intro same
    refine ⟨same ▸ model_mem_omega _,?_⟩
    rw [same,project_value]
  · rintro ⟨inside,same⟩
    exact (project_value_of_mem inside).symm.trans (congrArg DirectTranslation.Model.val same)

@[simp] theorem liftFunction_value {n : Nat} (f : (Fin n → N) → N) (inputs : Fin n → N) :
    liftFunction f (fun i => (inputs i).val) = (f inputs).val := by
  simp only [liftFunction,project_value]

theorem liftFunction_mem {n : Nat} (f : (Fin n → N) → N) (inputs : Fin n → V) :
    liftFunction f inputs ∈ (ω : V) := model_mem_omega _

@[definability] theorem all_defined {n : Nat} {P : (Fin n → V) → N → Prop}
    (defined : Language.Definable ℒₛₑₜ
      (fun inputs : Fin (n+1) → V => P (fun i => inputs i.succ) (projectOmega (inputs 0)))) :
    Language.Definable ℒₛₑₜ (fun inputs : Fin n → V => ∀ number : N, P inputs number) := by
  apply (Language.Definable.all (R := fun inputs point => P inputs (projectOmega point)) defined).of_iff
  intro inputs
  constructor
  · intro all point
    exact all (projectOmega point)
  · intro all number
    simpa only [project_value] using all number.val

@[definability] theorem exists_defined {n : Nat} {P : (Fin n → V) → N → Prop}
    (defined : Language.Definable ℒₛₑₜ
      (fun inputs : Fin (n+1) → V => P (fun i => inputs i.succ) (projectOmega (inputs 0)))) :
    Language.Definable ℒₛₑₜ (fun inputs : Fin n → V => ∃ number : N, P inputs number) := by
  apply (Language.Definable.exs (R := fun inputs point => P inputs (projectOmega point)) defined).of_iff
  intro inputs
  constructor
  · rintro ⟨number,holds⟩
    exact ⟨number.val,by simpa only [project_value] using holds⟩
  · rintro ⟨point,holds⟩
    exact ⟨projectOmega point,holds⟩

end OpenTuring.SetTheory.Recursion.Omega
