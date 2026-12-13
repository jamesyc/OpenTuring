module
public import Foundation.FirstOrder.Arithmetic.Schemata
@[expose] public section

namespace OpenTuring.ArithmeticModel
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- Forgetting a complexity bound retains ordinary first-order definability. -/
instance (priority := 100) sigmaOne_definable {M : Type*} [ORingStructure M]
    {n : Nat} {P : (Fin n → M) → Prop} [h : 𝚺ᴬ₁.Definable P] : Language.Definable ℒₒᵣ P := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.val, hp⟩

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Full induction for definable predicates with arbitrary model parameters. -/
theorem induction {P : M → Prop} (defined : ℒₒᵣ-predicate P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x := by
  let : M↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (fun _ => True) :=
    ⟨fun p hp => Theory.models (T := 𝗣𝗔) M (Or.inr hp)⟩
  letI : Inhabited M := ⟨0⟩
  obtain ⟨φ,hφ⟩ := defined
  exact InductionScheme.succ_induction (C := fun _ => True)
    ⟨φ.enumerateFVar,(Rew.rewriteMap φ.idxOfFVar) ▹ φ,trivial,
      by intro x; simp [Semiformula.eval_rewriteMap,hφ.iff]⟩ zero succ

/-- Strong induction on the internally ordered natural numbers, with the
same unrestricted formula and parameter scope as full PA induction. -/
theorem order_induction {P : M → Prop} (defined : ℒₒᵣ-predicate P)
    (step : ∀ x, (∀ y < x, P y) → P x) : ∀ x, P x := by
  have initial : ∀ x : M, ∀ y < x, P y := by
    apply induction (P := fun x => ∀ y < x, P y)
    · letI := defined
      definability
    · simp
    · intro x ih y hy
      rcases lt_or_eq_of_le (le_iff_lt_succ.mpr hy) with earlier | rfl
      · exact ih y earlier
      · exact step y ih
  exact fun x => initial (x + 1) x (by simp)

end OpenTuring.ArithmeticModel
