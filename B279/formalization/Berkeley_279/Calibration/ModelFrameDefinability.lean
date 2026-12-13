module
public import Berkeley_279.Calibration.ModelRegisterFrame
public import OpenTuring.Machine.Tape.ModelDefinability
@[expose] public section

namespace Berkeley_279.Native.Model
open Berkeley_279.Machine OpenTuring.Arithmetic.Machine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Reached frames form a Sigma-one predicate whenever their register fields do. -/
theorem at_definable (pc : String) (fields : Nat → M → M)
    (defined : ∀ i, 𝚺ᴬ₁-Function₁ (fields i)) :
    𝚺ᴬ₁-Predicate (fun w : M => At pc (fun i => fields i w)) := by
  let vals (i : Nat) (v : Fin 2 → M) := value (fun j => fields j (v 1)) (v 0) i
  have hv (i : Nat) : 𝚺ᴬ₁.DefinableFunction (vals i) := by
    by_cases pad : i = 9
    · simpa only [vals,value,OpenTuring.RegisterMachine.DecoderFrame.UnaryLayout.values,layout,pad,↓reduceIte] using
        (by definability : 𝚺ᴬ₁.DefinableFunction (fun v : Fin 2 → M => v 0))
    · letI := defined i
      simpa only [vals,value,OpenTuring.RegisterMachine.DecoderFrame.UnaryLayout.values,layout,pad,↓reduceIte] using
        (Bounding.HierarchySymbol.DefinableFunction₁.comp (F := fields i)
          (by definability : 𝚺ᴬ₁.DefinableFunction (fun v : Fin 2 → M => v 1)))
  let c := frame pc 55 «variables»
  have rear := OpenTuring.Machine.Tape.Model.word_definable c.rear vals hv
  have front := OpenTuring.Machine.Tape.Model.word_definable c.front vals hv
  letI : 𝚺ᴬ₁-Function₃ (encode (M := M)) := encode_definable
  have state : 𝚺ᴬ₁.DefinableFunction (fun _ : Fin 2 → M => (106 : M)) := .const _
  have coded : 𝚺ᴬ₁.DefinableFunction (fun v : Fin 2 → M =>
      registerCode pc (fun j => fields j (v 1)) (v 0)) :=
    Bounding.HierarchySymbol.DefinableFunction₃.comp (F := encode) state rear front
  have reaches : 𝚺ᴬ₁-Relation (Reaches (M := M) mirrorMachine) := Reaches.definable _
  exact (reaches.comp (Bounding.HierarchySymbol.DefinableFunction.const 0) coded).exs

end Berkeley_279.Native.Model
