module
public import OpenTuring.Arithmetic.NativePA.Definability
public import OpenTuring.Arithmetic.FullInduction
public import OpenTuring.ClassicalProof.Arithmetic.Internal.ModelBridge
public import OpenTuring.RegisterMachine.ModelArithmetic
@[expose] public section

namespace OpenTuring.Arithmetic.NativePA
open OpenTuring.FirstOrder
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.ClassicalProof OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Arithmetic.Model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAStructure V := arithmeticStructure V
local instance : PAModel V := model

@[simp] theorem raw_ofNatA (n : Nat) : (ofNatA (PAM V) n).raw = (n : V) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (ofNatA (PAM V) n).raw + 1 = ((n+1 : Nat) : V)
    rw [Nat.cast_succ,ih]

/-- Transfer invariants through internally finite register traces. The
invariant may be any Foundation-definable predicate on the state code. -/
theorem reaches_preserves {R P : Nat} (prog : OpenTuring.RegisterMachine.Program (Fin R) (Fin P))
    (holds : ArithRMState (PAM V) R P → Prop) (predicate : V → Prop)
    (defined : ℒₒᵣ-predicate predicate)
    (reads : ∀ s, predicate (encodeRMStateA (PAM V) s).raw ↔ holds s)
    (step : ∀ s t, holds s → ArithRMStep (PAM V) prog s t → holds t)
    {k a b : PAM V} {s t : ArithRMState (PAM V) R P}
    (run : ArithRMReaches (PAM V) prog k a b s t) (initial : holds s) : holds t := by
  have hPA := pam_models_PA (M := V)
  letI : ℒₒᵣ-function₁ (fun i : V => (betaA (PAM V) a b ⟨i⟩).raw) :=
    function_raw (pa_definable_beta hPA (.const a) (.const b) (.proj 0))
  letI := defined
  have invariant : ℒₒᵣ-predicate (fun i : V =>
      leA (PAM V) ⟨i⟩ k → predicate (betaA (PAM V) a b ⟨i⟩).raw) :=
    (definable_raw ((FiniteDefinable.app₂ definable_le (FiniteDefinableFunction.proj 0) (.const k)))).imp
      (Language.DefinablePred.comp (P := predicate) (by definability))
  have all : ∀ i : V,
      leA (PAM V) ⟨i⟩ k → predicate (betaA (PAM V) a b ⟨i⟩).raw := by
    apply OpenTuring.ArithmeticModel.induction invariant
    · intro _
      change predicate (betaA (PAM V) a b (zeroA (PAM V))).raw
      rw [run.1]
      exact (reads s).mpr initial
    · intro i ih bound
      change leA (PAM V) (succA (PAM V) ⟨i⟩) k at bound
      have lt : ltA (PAM V) ⟨i⟩ k := by
        obtain ⟨d,hd⟩ := bound
        exact ⟨d,by simpa only [pa_succ_add hPA,(basicLaws_of_model hPA).add_succ] using hd⟩
      obtain ⟨u,v,first,last,edge⟩ := run.2.1 ⟨i⟩ lt
      have prior : holds u := (reads u).mp (by
        rw [←first]
        exact ih ((pa_lt_iff_le_and_ne hPA).mp lt).1)
      change predicate (betaA (PAM V) a b (succA (PAM V) ⟨i⟩)).raw
      rw [last]
      exact (reads v).mpr (step u v prior edge)
  apply (reads t).mp
  rw [←run.2.2]
  exact all k.raw (pa_le_refl hPA k)

theorem unpack_definable {n : Nat} (r : Fin n) :
    FiniteDefinableFunction L_arith (PAM V) (fun arguments : Fin 1 → (PAM V) => ((fun code => unpackFinA (PAM V) n code r)) (arguments 0)) := by
  have hPA := pam_models_PA (M := V)
  induction n with
  | zero => exact r.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) r
    · exact pa_definableFun1_cFst hPA
    · exact FiniteDefinableFunction.comp
        (f := fun code => unpackFinA (PAM V) n code j) (ih j) (pa_definableFun1_cSnd hPA)

end OpenTuring.Arithmetic.NativePA
