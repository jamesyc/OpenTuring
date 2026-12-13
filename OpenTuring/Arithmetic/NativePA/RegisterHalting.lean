module
public import OpenTuring.Arithmetic.NativePA.Reachability
public import OpenTuring.RegisterMachine.ModelTransfer

/-! Apply Foundation's induction to halting from parameterized register files.
Only the individual coordinates have to be definable. -/
@[expose] public section
namespace OpenTuring.Arithmetic.NativePA
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Arithmetic.Model OpenTuring.RegisterMachine.ModelTransfer

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAStructure V := arithmeticStructure V
local instance : PAModel V := model

private noncomputable def pair (x y : V) : V := (cPairA (PAM V) ⟨x⟩ ⟨y⟩).raw

variable {n r l : Nat}

private theorem packed (f : (Fin n → V) → Fin r → V)
    (hf : ∀ i, Language.DefinableFunction ℒₒᵣ (fun v => f v i)) :
    Language.DefinableFunction ℒₒᵣ (fun v =>
      (packFinA (PAM V) (fun i => ⟨f v i⟩)).raw) := by
  induction r with
  | zero => exact Language.DefinableFunction.const _
  | succ r ih =>
    let : ℒₒᵣ-function₂ (pair (V := V)) := function_raw (pa_definableFun2_cPair pam_models_PA)
    exact Language.DefinableFunction₂.comp (F := pair) (hf 0)
      (ih (fun v i => f v i.succ) (fun i => hf i.succ))

theorem registerHalting_defined (prog : OpenTuring.RegisterMachine.Program (Fin r) (Fin l))
    (pc : Fin l) (f : (Fin n → V) → Fin r → V)
    (hf : ∀ i, Language.DefinableFunction ℒₒᵣ (fun v => f v i)) :
    Language.Definable ℒₒᵣ (fun v =>
      ArithRMHalts (PAM V) prog ⟨pc, fun i => ⟨f v i⟩⟩) := by
  let : ℒₒᵣ-function₂ (pair (V := V)) := function_raw (pa_definableFun2_cPair pam_models_PA)
  let : ℒₒᵣ-predicate (fun x : V => ArithRMHaltsCode (PAM V) prog ⟨x⟩) :=
    definable_raw (pa_definable1_arithRMHaltsCode pam_models_PA prog)
  have h := Language.DefinablePred.comp (L := ℒₒᵣ)
    (P := fun x : V => ArithRMHaltsCode (PAM V) prog ⟨x⟩)
    (Language.DefinableFunction₂.comp (F := pair)
      (Language.DefinableFunction.const (ofNatA (PAM V) pc.val).raw) (packed f hf))
  refine h.of_iff fun v => ?_
  symm
  constructor
  · rintro ⟨s,he,stop⟩
    change encodeRMStateA (PAM V) ⟨pc, fun i => ⟨f v i⟩⟩ = encodeRMStateA _ s at he
    rw [pa_encodeRMState_inj pam_models_PA he]
    exact stop
  · exact fun stop => ⟨⟨pc, fun i => ⟨f v i⟩⟩,rfl,stop⟩

end OpenTuring.Arithmetic.NativePA
