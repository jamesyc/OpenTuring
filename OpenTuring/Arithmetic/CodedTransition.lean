module
public import OpenTuring.Arithmetic.Iteration

/-! A deterministic coded transition and two definable endpoints.
The clock counts steps inside the arithmetic model. -/
@[expose] public section

namespace OpenTuring.Arithmetic

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic OpenTuring.Arithmetic.Machine
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

structure CodedTransition where
  step : 𝚺ᴬ₁.Semisentence 2
  initial : 𝚺ᴬ₁.Semisentence 1
  observe : 𝚺ᴬ₁.Semisentence 1

namespace CodedTransition

variable (S : CodedTransition)

def reaches : 𝚺ᴬ₁.Semisentence 0 :=
  .mkSigma “∃ start time out, !S.initial start ∧
    !((iterationBlueprint S.step).resultDef) out time start ∧ !S.observe out”

structure Reading (M : Type) [ORingStructure M] where
  tick : M → M
  starts : M → Prop
  observed : M → Prop
  step_iff : ∀ out start, S.step.val.Evalb ![out, start] ↔ out = tick start
  initial_iff : ∀ start, S.initial.val.Evalb ![start] ↔ starts start
  observe_iff : ∀ out, S.observe.val.Evalb ![out] ↔ observed out

variable {S} {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def Reading.atTime (R : S.Reading M) (n start : M) : M :=
  (iterationConstruction S.step R.tick R.step_iff).result ![start] n

theorem reaches_iff (R : S.Reading M) : S.reaches.val.Evalb (![] : Fin 0 → M) ↔
    ∃ start time, R.starts start ∧ R.observed (R.atTime time start) := by
  have clock (out time start : M) :
      (iterationBlueprint S.step).resultDef.val.Evalb ![out,time,start] ↔ out = R.atTime time start := by
    simp only [(iterationConstruction S.step R.tick R.step_iff).result_defined_iff,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Reading.atTime]
    rfl
  simp [reaches, R.initial_iff, R.observe_iff, clock]

/-- A coding of native configurations for the standard model `Nat`.
Supply a one-step law and readings of the endpoints. Every initial code
must represent a native start. Use `CodedTransition.reaches_iff` for a
clock whose times range over an arbitrary arithmetic model. -/
structure NativeCoding (R : S.Reading Nat) (C : Type*) where
  encode : C → Nat
  next : C → C
  initial : C → Prop
  observe : C → Prop
  starts_iff : ∀ code, R.starts code ↔ ∃ c, initial c ∧ encode c = code
  step_eq : ∀ c, R.tick (encode c) = encode (next c)
  observe_iff : ∀ c, R.observed (encode c) ↔ observe c

theorem NativeCoding.atTime_eq {R : S.Reading Nat} {C : Type*} (K : NativeCoding R C) (c : C) (n : Nat) :
    R.atTime n (K.encode c) = K.encode (K.next^[n] c) := by
  induction n with
  | zero => unfold Reading.atTime; rw [PR.Construction.result_zero]; rfl
  | succ n ih =>
    change (iterationConstruction S.step R.tick R.step_iff).result ![K.encode c] (n+1) = _
    rw [PR.Construction.result_succ]
    exact (congrArg R.tick ih).trans (K.step_eq _ ) |>.trans (by rw [Function.iterate_succ_apply'])

theorem NativeCoding.reaches_iff {R : S.Reading Nat} {C : Type*} (K : NativeCoding R C) :
    S.reaches.val.Evalb (![] : Fin 0 → Nat) ↔ ∃ c n, K.initial c ∧ K.observe (K.next^[n] c) := by
  rw [CodedTransition.reaches_iff R]
  constructor
  · rintro ⟨code, n, start, finish⟩
    obtain ⟨c, hc, rfl⟩ := (K.starts_iff code).mp start
    exact ⟨c, n, hc, (K.observe_iff _).mp (K.atTime_eq c n ▸ finish)⟩
  · rintro ⟨c, n, hc, finish⟩
    exact ⟨K.encode c, n, (K.starts_iff _).mpr ⟨c, hc, rfl⟩,
      (K.atTime_eq c n).symm ▸ (K.observe_iff _).mpr finish⟩

end CodedTransition
end OpenTuring.Arithmetic
