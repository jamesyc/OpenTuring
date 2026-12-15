module
public import OpenTuring.FirstOrder.ProofInternalization

/-! Internal instantiation of fixed finite proof templates.
The arity bound concerns the fixed template only. Each argument is an
arbitrary internal term code and need not be a standard quotation. -/
@[expose] public section
namespace OpenTuring.FirstOrder.ProofInternalization
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.DecidableEq] [L.Encodable] [L.LORDefinable]
variable {T : FFL.FirstOrder.Theory L} [T.Δ₁]

/-- Reuse a proved template with at most four parameters at arbitrary internal
terms. The proof uses the existing internal substitution and quantifier rules. -/
noncomputable def finiteTemplate {n : Nat} (p : Semisentence L n)
    (proof : T.Proof (∀¹* p)) (arguments : Fin n → Bootstrapping.Term V L) (bound : n ≤ 4) :
    T.internalize V ⊢! (⌜p⌝ : Bootstrapping.Semiformula V L n).subst arguments := by
  cases n with
  | zero =>
    have same : arguments = ![] := funext (fun i => Fin.elim0 i)
    subst arguments
    simpa using theoryProof (V := V) proof
  | succ n =>
    cases n with
    | zero =>
      have same : ![arguments 0] = arguments := funext (fun i => by
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i)
      rw [←same]
      exact TProof.specialize (by simpa [allClosure_succ] using theoryProof (V := V) proof) _
    | succ n =>
      cases n with
      | zero =>
        have same : ![arguments 0,arguments 1] = arguments := funext (fun i => Fin.cases rfl (fun i =>
          Fin.cases rfl (fun i => Fin.elim0 i) i) i)
        rw [←same]
        exact TProof.specialize₂ (by simpa [allClosure_succ] using theoryProof (V := V) proof) _ _
      | succ n =>
        cases n with
        | zero =>
          have same : ![arguments 0,arguments 1,arguments 2] = arguments := funext (fun i => Fin.cases rfl (fun i =>
            Fin.cases rfl (fun i => Fin.cases rfl (fun i => Fin.elim0 i) i) i) i)
          rw [←same]
          exact TProof.specialize₃ (by simpa [allClosure_succ] using theoryProof (V := V) proof) _ _ _
        | succ n =>
          cases n with
          | zero =>
            have same : ![arguments 0,arguments 1,arguments 2,arguments 3] = arguments :=
              funext (fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun i =>
                Fin.cases rfl (fun i => Fin.cases rfl (fun i => Fin.elim0 i) i) i) i) i)
            rw [←same]
            exact TProof.specialize₄ (by simpa [allClosure_succ] using theoryProof (V := V) proof) _ _ _ _
          | succ n => omega

end OpenTuring.FirstOrder.ProofInternalization
