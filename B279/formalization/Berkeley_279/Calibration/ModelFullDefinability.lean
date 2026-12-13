module
public import Berkeley_279.Calibration.ModelRegisterFrame
public import OpenTuring.Machine.Tape.FullDefinability
@[expose] public section

namespace Berkeley_279.Native.Model
open Berkeley_279.Machine OpenTuring.Arithmetic.Machine OpenTuring.ArithmeticModel
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem at_fully_definable (pc : String) {n : Nat} (fields : Nat → (Fin n → M) → M)
    (defined : ∀ i, Language.DefinableFunction ℒₒᵣ (fields i)) :
    Language.Definable ℒₒᵣ (fun v : Fin n → M => At pc (fun i => fields i v)) := by
  let vals (i : Nat) (v : Fin (n+1) → M) := value (fun j => fields j (v ·.succ)) (v 0) i
  have hv (i : Nat) : Language.DefinableFunction ℒₒᵣ (vals i) := by
    by_cases pad : i = 9
    · simpa only [vals,value,OpenTuring.RegisterMachine.DecoderFrame.UnaryLayout.values,layout,pad,↓reduceIte] using
        (Language.DefinableFunction.projection (L := ℒₒᵣ) (M := M) (0 : Fin (n+1)))
    · simpa only [vals,value,OpenTuring.RegisterMachine.DecoderFrame.UnaryLayout.values,layout,pad,↓reduceIte,Fin.cases_zero,Fin.cases_succ] using
        ((defined i).retraction (Fin.cases 0 (fun j => j.succ.succ)))
  let c := frame pc 55 «variables»
  have rear := OpenTuring.Machine.Tape.Model.word_fully_definable c.rear vals hv
  have front := OpenTuring.Machine.Tape.Model.word_fully_definable c.front vals hv
  letI : ℒₒᵣ-function₃ (encode (M := M)) := sigma_definable encode_definable
  have state : Language.DefinableFunction ℒₒᵣ (fun _ : Fin (n+1) → M => (106 : M)) := .const _
  have coded : Language.DefinableFunction ℒₒᵣ (fun v : Fin (n+1) → M =>
      registerCode pc (fun j => fields j (v ·.succ)) (v 0)) :=
    Language.DefinableFunction₃.comp (F := encode) state rear front
  letI : ℒₒᵣ-relation (Reaches (M := M) mirrorMachine) := sigma_definable (Reaches.definable _)
  exact (Language.DefinableRel.comp (P := Reaches mirrorMachine)
    (Language.DefinableFunction.const 0) coded).exs

end Berkeley_279.Native.Model
