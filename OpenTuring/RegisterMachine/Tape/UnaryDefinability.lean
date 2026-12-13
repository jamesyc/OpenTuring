module
public import OpenTuring.RegisterMachine.Tape.UnaryModelSimulation
public import OpenTuring.Machine.Tape.ModelDefinability

/-! A fixed unary frame is definable for any definable register projection. -/
@[expose] public section
namespace OpenTuring.RegisterMachine.DecoderFrame.UnaryLayout
open OpenTuring.Machine.Packed OpenTuring.Arithmetic.Machine OpenTuring.Machine.Tape OpenTuring.Machine.Tape.Model
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {format : RowFormat} (layout : UnaryLayout) (machine : Machine format) (width : Nat)

theorem reachable_definable (pc : List Bool) (read : Nat → M → M)
    (defined : ∀ i, 𝚺ᴬ₁-Function₁ (read i)) :
    𝚺ᴬ₁-Predicate (fun w : M => layout.Reachable machine width pc (fun i => read i w)) := by
  let vals (i : Nat) (v : Fin 2 → M) := layout.values (fun j => read j (v 1)) (v 0) i
  have hv (i : Nat) : 𝚺ᴬ₁.DefinableFunction (vals i) := by
    by_cases pad : i = layout.count
    · simpa only [vals, values, pad, ↓reduceIte] using
        (by definability : 𝚺ᴬ₁.DefinableFunction (fun v : Fin 2 → M => v 0))
    · letI := defined i
      simpa only [vals, values, pad, ↓reduceIte] using
        (Bounding.HierarchySymbol.DefinableFunction₁.comp (F := read i)
          (by definability : 𝚺ᴬ₁.DefinableFunction (fun v : Fin 2 → M => v 1)))
  let c := layout.frameAtLeast pc width «variables»
  have rear := Model.word_definable c.rear vals hv
  have front := Model.word_definable c.front vals hv
  letI : 𝚺ᴬ₁-Function₃ (encode (M := M)) := encode_definable
  have number : 𝚺ᴬ₁.DefinableFunction (fun _ : Fin 2 → M => (layout.root : M)) := .const _
  have coded : 𝚺ᴬ₁.DefinableFunction (fun v : Fin 2 → M => code c (fun i => vals i v)) :=
    Bounding.HierarchySymbol.DefinableFunction₃.comp (F := encode) number rear front
  have reaches : 𝚺ᴬ₁-Relation (Reaches (M := M) machine) := Reaches.definable _
  exact (reaches.comp (Bounding.HierarchySymbol.DefinableFunction.const 0) coded).exs

end OpenTuring.RegisterMachine.DecoderFrame.UnaryLayout
