module
public import OpenTuring.Calculus.CGB2.Semantics.Freshness
public import OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Semantics
open OpenTuring.Logic.Membership

variable {V : Type u} {mem : V → V → Prop}

private def named (n : Nat) (ρ : Nat → Nat) : OpenTuring.Logic.Membership.Formula → OpenTuring.Calculus.CGB2.Primitive.Formula
  | .bot => .F
  | .eq x y => .I (.E (ρ x) (ρ y)) .F
  | .mem x y => .I (.N (ρ x) (ρ y)) .F
  | .and p q => .I (.I (named n ρ p) (.I (named n ρ q) .F)) .F
  | .or p q => .I (.I (named n ρ p) .F) (named n ρ q)
  | .imp p q => .I (named n ρ p) (named n ρ q)
  | .all p => .Q (2*n+3) (named (n+1) (pushValue ρ (2*n+3)) p)
  | .ex p => .I (.Q (2*n+3) (.I (named (n+1) (pushValue ρ (2*n+3)) p) .F)) .F

private def Fresh (n : Nat) (ρ : Nat → Nat) : Prop :=
  ∀ k i, n ≤ k → ρ i ≠ 2*k+3

private theorem interpret_named (n : Nat) (ρ : Nat → Nat) (p : OpenTuring.Logic.Membership.Formula)
    (fresh : Fresh n ρ) (v : Nat → V) :
    (named n ρ p).eval mem (fun x y => x ≠ y) v ↔ eval mem p (v ∘ ρ) := by
  classical
  induction p generalizing n ρ v with
  | bot => rfl
  | eq | mem => simp [named, OpenTuring.Calculus.CGB2.Primitive.Formula.eval, eval]
  | imp p q ip iq => exact imp_congr (ip _ _ fresh _) (iq _ _ fresh _)
  | and p q ip iq =>
    change (¬(_ → ¬_)) ↔ _ ∧ _
    rw [ip _ _ fresh _, iq _ _ fresh _]
    simp
  | or p q ip iq =>
    change (¬_ → _) ↔ _ ∨ _
    rw [ip _ _ fresh _, iq _ _ fresh _]
    grind
  | all p ih | ex p ih =>
    have hf : Fresh (n+1) (pushValue ρ (2*n+3)) := by
      intro k i hk
      cases i with
      | zero => change 2*n+3 ≠ 2*k+3; omega
      | succ j => exact fresh k j (by omega)
    have hv (x : V) : (OpenTuring.Store.set v (2*n+3) x) ∘ pushValue ρ (2*n+3) =
        pushValue (v ∘ ρ) x := by
      funext i
      cases i with
      | zero => simp [OpenTuring.Store.set, pushValue]
      | succ j => simp [OpenTuring.Store.set, pushValue, fresh n j (by omega)]
    first
    | change (∀ x, _) ↔ ∀ x, _
      apply forall_congr'
      intro x
      simpa only [hv] using ih _ _ hf (OpenTuring.Store.set v (2*n+3) x)
    | change (¬∀ x, ¬_) ↔ ∃ x, _
      rw [Classical.not_forall]
      apply exists_congr
      intro x
      simp only [Classical.not_not]
      simpa only [hv] using ih _ _ hf (OpenTuring.Store.set v (2*n+3) x)

private def slot : Nat → Nat
  | 0 => 1
  | 1 => 0
  | i+2 => 2*i+4

/-- Ordinary de Bruijn definability with two distinguished arguments and
finitely many parameters (only finitely many assignment slots are read). -/
def DefRel (mem : V → V → Prop) (R : V → V → Prop) : Prop :=
  ∃ (p : OpenTuring.Logic.Membership.Formula) (v : Nat → V),
    ∀ x y, eval mem p (pushValue (pushValue v y) x) ↔ R x y

/-- Compile a definable relation into a primitive matrix. Slots 0 and 1
are target and source. All parameter slots begin at 4; odd slots are binders. -/
theorem matrix_of_defRel {R : V → V → Prop} (definable : DefRel mem R) :
    ∃ (p : OpenTuring.Calculus.CGB2.Primitive.Formula) (s : Nat → V),
      ∀ t, (∀ i, 2 ≤ i → t i = s i) →
        (Holds mem t p.code ↔ R (t 1) (t 0)) := by
  obtain ⟨p, v, hv⟩ := definable
  let φ := named 0 slot p
  let s : Nat → V := fun j => v ((j - 4)/2)
  refine ⟨φ, s, fun t ht => ?_⟩
  have hf : Fresh 0 slot := by
    intro k i _
    rcases i with _ | ⟨_ | i⟩ <;> simp only [slot] <;> omega
  have he : t ∘ slot = pushValue (pushValue v (t 0)) (t 1) := by
    funext i
    rcases i with _ | ⟨_ | i⟩
    · rfl
    · rfl
    · change t (2*i+4) = v i
      rw [ht _ (by omega)]
      change v ((2*i+4-4)/2) = v i
      congr 1; omega
  exact (holds_code mem t φ).trans ((interpret_named 0 slot p hf t).trans (he ▸ hv _ _))

end OpenTuring.Calculus.CGB2.Semantics
