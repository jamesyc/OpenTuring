module
public import OpenTuring.Machine.Tape.ModelWords

@[expose] public section

namespace OpenTuring.Machine.Tape.Model
open OpenTuring.Arithmetic.Machine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem pushBit_definable (bit : Bool) : 𝚺ᴬ₁-Function₁ (pushBit (M := M) bit) :=
  (show 𝚺ᴬ₁-Function₁ (pushBit (M := M) bit) via pushBitDef bit from
    .mk fun v => by
      rw [Matrix.fun_eq_vec_two v]
      simpa only [Matrix.cons_val_zero,Matrix.cons_val_one,
        show Fin.succ (0 : Fin 1) = (1 : Fin 2) from rfl] using
        pushBitDef_eval bit (v 0) (v 1)).to_definable

/-- Fixed symbolic tapes with definable block lengths have definable values. -/
theorem word_definable {n : Nat} (xs : List Atom) (vals : Nat → (Fin n → M) → M)
    (defined : ∀ i, 𝚺ᴬ₁.DefinableFunction (vals i)) :
    𝚺ᴬ₁.DefinableFunction (fun v : Fin n → M => word (fun i => vals i v) xs) := by
  induction xs with
  | nil => exact .const 0
  | cons a xs ih =>
    cases a with
    | bit b =>
      letI : 𝚺ᴬ₁-Function₁ (pushBit (M := M) b) := pushBit_definable b
      exact Bounding.HierarchySymbol.DefinableFunction₁.comp (F := pushBit b) ih
    | rep i =>
      exact Bounding.HierarchySymbol.DefinableFunction₂.comp
        (F := repeatBit true) (defined i) ih

end OpenTuring.Machine.Tape.Model
