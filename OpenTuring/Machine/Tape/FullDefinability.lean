module
public import OpenTuring.Machine.Tape.ModelDefinability
public import OpenTuring.Arithmetic.FullDefinability

@[expose] public section

namespace OpenTuring.Machine.Tape.Model
open OpenTuring.Arithmetic.Machine OpenTuring.ArithmeticModel
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem word_fully_definable {n : Nat} (xs : List Atom)
    (vals : Nat → (Fin n → M) → M)
    (defined : ∀ i, Language.DefinableFunction ℒₒᵣ (vals i)) :
    Language.DefinableFunction ℒₒᵣ (fun v : Fin n → M => word (fun i => vals i v) xs) := by
  induction xs with
  | nil => exact .const 0
  | cons a xs ih =>
    cases a with
    | bit b =>
      letI : ℒₒᵣ-function₁ (pushBit (M := M) b) := sigma_definable (pushBit_definable b)
      exact Language.DefinableFunction₁.comp (F := pushBit b) ih
    | rep i =>
      letI : ℒₒᵣ-function₂ (repeatBit (M := M) true) := sigma_definable (n := 1) (by infer_instance)
      exact Language.DefinableFunction₂.comp (F := repeatBit true) (defined i) ih

end OpenTuring.Machine.Tape.Model
