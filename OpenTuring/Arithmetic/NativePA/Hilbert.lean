module
public import OpenTuring.Arithmetic.NativePA.Reachability

/-! Hilbert proofs whose line numbers and β-sequences live in a PA model.
The client provides the permitted axioms, implication and binder. -/
@[expose] public section
namespace OpenTuring.Arithmetic.NativePA.Hilbert
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Arithmetic.Model

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAStructure V := arithmeticStructure V
local instance : PAModel V := model

noncomputable def line (a b i : V) := (betaA (PAM V) ⟨a⟩ ⟨b⟩ ⟨i⟩).raw

def Step (axiomAt : V → Prop) (imp all : V → V → V) (a b i : V) : Prop :=
  axiomAt (line a b i) ∨
  (∃ j < i, ∃ k < i, line a b j = imp (line a b k) (line a b i)) ∨
  (∃ j < i, ∃ x, line a b i = all x (line a b j))

def Derives (axiomAt : V → Prop) (imp all : V → V → V) (p : V) : Prop :=
  ∃ n a b, (∀ i ≤ n, Step axiomAt imp all a b i) ∧ line a b n = p

theorem line_defined : ℒₒᵣ-function₃ (line (V := V)) :=
  function_raw (pa_definable_beta pam_models_PA (.proj 0) (.proj 1) (.proj 2))

/-- Induct on the internal line number. The target invariant must be
definable. No decoding of the derivation into a Lean list is required. -/
theorem eliminate {axiomAt : V → Prop} {imp all : V → V → V} {P : V → Prop}
    (defined : ℒₒᵣ-predicate P)
    (base : ∀ {x}, axiomAt x → P x)
    (mp : ∀ {x y}, P (imp x y) → P x → P y)
    (gen : ∀ x {p}, P p → P (all x p))
    {p : V} (proof : Derives axiomAt imp all p) : P p := by
  obtain ⟨n,a,b,steps,rfl⟩ := proof
  have valid : ∀ i, i ≤ n → P (line a b i) := by
    apply OpenTuring.ArithmeticModel.order_induction
    · let := defined
      apply Language.Definable.imp
      · definability
      apply Language.DefinablePred.comp (P := P)
      let := line_defined (V := V)
      definability
    intro i ih le
    have prev {j} (h : j < i) := ih j h (le_trans h.le le)
    rcases steps i le with ax | ⟨j,hj,k,hk,e⟩ | ⟨j,hj,x,e⟩
    · exact base ax
    · have major := prev hj
      rw [e] at major
      exact mp major (prev hk)
    · rw [e]
      exact gen x (prev hj)
  exact valid n le_rfl

end OpenTuring.Arithmetic.NativePA.Hilbert
