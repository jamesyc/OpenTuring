module
public import OpenTuring.Logic.Membership
public import OpenTuring.Calculus.CGB2.Named.Semantics

/-! A fixed-name presentation of de Bruijn formulas. Binder names decrease
with quantifier height, while free names can be placed above a finite bound.
The chosen binders are unchanged by renaming free de Bruijn indices. -/

@[expose] public section
namespace OpenTuring.Calculus.CGB2.Named.Debruijn
open OpenTuring.ClassicalProof.Named

def height : OpenTuring.Logic.Membership.Formula → Nat
  | .bot | .eq _ _ | .mem _ _ => 0
  | .and p q | .or p q | .imp p q => max (height p) (height q)
  | .all p | .ex p => height p + 1

def encode (ρ : Nat → Nat) : OpenTuring.Logic.Membership.Formula → FOFormula
  | .bot => .bot
  | .eq x y => .eq (ρ x) (ρ y)
  | .mem x y => .mem (ρ x) (ρ y)
  | .and p q => .and (encode ρ p) (encode ρ q)
  | .or p q => .or (encode ρ p) (encode ρ q)
  | .imp p q => .imp (encode ρ p) (encode ρ q)
  | .all p => .all (height p) (encode (OpenTuring.Logic.Membership.pushValue ρ (height p)) p)
  | .ex p => .ex (height p) (encode (OpenTuring.Logic.Membership.pushValue ρ (height p)) p)

@[simp] theorem height_rename (p : OpenTuring.Logic.Membership.Formula) (σ : Nat → Nat) :
    height (OpenTuring.Logic.Membership.rename σ p) = height p := by
  induction p generalizing σ <;> simp_all [OpenTuring.Logic.Membership.rename, height]

theorem encode_rename (p : OpenTuring.Logic.Membership.Formula) (ρ σ : Nat → Nat) :
    encode ρ (OpenTuring.Logic.Membership.rename σ p) = encode (ρ ∘ σ) p := by
  have push_lift (ρ σ : Nat → Nat) (x : Nat) :
      OpenTuring.Logic.Membership.pushValue ρ x ∘ OpenTuring.Logic.Membership.lift σ = OpenTuring.Logic.Membership.pushValue (ρ ∘ σ) x := by
    funext i
    cases i <;> rfl
  induction p generalizing ρ σ <;> simp_all only [OpenTuring.Logic.Membership.rename, encode, height_rename, Function.comp_apply]

theorem encode_hasBound (p : OpenTuring.Logic.Membership.Formula) (ρ : Nat → Nat) (x : Nat)
    (above : height p ≤ x) : (encode ρ p).hasBound x = false := by
  induction p generalizing ρ with
  | bot | eq | mem => rfl
  | and p q ip iq | or p q ip iq | imp p q ip iq =>
    have left := ip ρ (Nat.le_trans (Nat.le_max_left _ _) above)
    have right := iq ρ (Nat.le_trans (Nat.le_max_right _ _) above)
    simp [encode, FOFormula.and, FOFormula.or, FOFormula.not, FOFormula.hasBound, left, right]
  | all p ih | ex p ih =>
    have low : height p ≤ x := by simpa only [height] using Nat.le_of_succ_le above
    have different : x ≠ height p := by simp only [height] at above; omega
    simp [encode, FOFormula.ex, FOFormula.not, FOFormula.hasBound,
      natEq_false_of_ne different, ih _ low]

/-- Substitution of a name outside the binder range acts only on the free
environment. The target name need not be fresh for this syntactic equality. -/
theorem encode_subst (p : OpenTuring.Logic.Membership.Formula) (ρ : Nat → Nat) (x y : Nat)
    (above : height p ≤ x) :
    (encode ρ p).subst x y = encode (fun i => if ρ i = x then y else ρ i) p := by
  induction p generalizing ρ with
  | bot | eq | mem => rfl
  | and p q ip iq | or p q ip iq | imp p q ip iq =>
    have left := ip ρ (Nat.le_trans (Nat.le_max_left _ _) above)
    have right := iq ρ (Nat.le_trans (Nat.le_max_right _ _) above)
    simp only [encode, FOFormula.and, FOFormula.or, FOFormula.not, FOFormula.subst, left, right]
  | all p ih | ex p ih =>
    have low : height p ≤ x := by simp only [height] at above; omega
    have different : height p ≠ x := by simp only [height] at above; omega
    have env : (fun i => if OpenTuring.Logic.Membership.pushValue ρ (height p) i = x then y else OpenTuring.Logic.Membership.pushValue ρ (height p) i) =
        OpenTuring.Logic.Membership.pushValue (fun i => if ρ i = x then y else ρ i) (height p) := by
      funext i
      cases i with
      | zero => exact ite_eq_right different
      | succ i => rfl
    simp only [encode, FOFormula.ex, FOFormula.not, FOFormula.subst, different, ite_false,
      ih _ low, env]

theorem encode_substVar (p : OpenTuring.Logic.Membership.Formula) (ρ : Nat → Nat) (y : Nat)
    (avoids : ∀ i, ρ i ≠ height p) :
    (encode (OpenTuring.Logic.Membership.pushValue ρ (height p)) p).subst (height p) y =
      encode (OpenTuring.Logic.Membership.pushValue ρ y) p := by
  rw [encode_subst p _ _ _ (Nat.le_refl _)]
  congr 1
  funext i
  cases i <;> simp [OpenTuring.Logic.Membership.pushValue, avoids]

theorem encode_subst_head (p : OpenTuring.Logic.Membership.Formula) (ρ : Nat → Nat) (x y : Nat)
    (above : height p ≤ x) (avoids : ∀ i, ρ i ≠ x) :
    (encode (OpenTuring.Logic.Membership.pushValue ρ x) p).subst x y = encode (OpenTuring.Logic.Membership.pushValue ρ y) p := by
  rw [encode_subst p _ _ _ above]
  congr 1
  funext i
  cases i <;> simp [OpenTuring.Logic.Membership.pushValue, avoids]

theorem encode_hasFree (p : OpenTuring.Logic.Membership.Formula) (ρ : Nat → Nat) (x : Nat)
    (avoids : ∀ i, ρ i ≠ x) : (encode ρ p).hasFree x = false := by
  induction p generalizing ρ with
  | bot => rfl
  | eq a b | mem a b =>
    simp [encode, FOFormula.hasFree, natEq_false_of_ne (Ne.symm (avoids a)),
      natEq_false_of_ne (Ne.symm (avoids b))]
  | and p q ip iq | or p q ip iq | imp p q ip iq =>
    simp [encode, FOFormula.and, FOFormula.or, FOFormula.not, FOFormula.hasFree,
      ip ρ avoids, iq ρ avoids]
  | all p ih | ex p ih =>
    by_cases same : x = height p
    · simp [encode, FOFormula.ex, FOFormula.not, FOFormula.hasFree, same]
    · have all : ∀ i, OpenTuring.Logic.Membership.pushValue ρ (height p) i ≠ x := by
        intro i
        cases i with
        | zero => exact Ne.symm same
        | succ i => exact avoids i
      simp [encode, FOFormula.ex, FOFormula.not, FOFormula.hasFree, ih _ all]

theorem encode_congr (p : OpenTuring.Logic.Membership.Formula) {n : Nat} (bound : OpenTuring.Logic.Membership.Bound p n)
    (ρ σ : Nat → Nat) (same : ∀ i < n, ρ i = σ i) : encode ρ p = encode σ p := by
  induction p generalizing n ρ σ with
  | bot => rfl
  | eq a b | mem a b => simp only [encode, same a bound.1, same b bound.2]
  | and p q ip iq | or p q ip iq | imp p q ip iq =>
    simp only [encode, ip bound.1 ρ σ same, iq bound.2 ρ σ same]
  | all p ih | ex p ih =>
    have equal : ∀ i < n + 1, OpenTuring.Logic.Membership.pushValue ρ (height p) i = OpenTuring.Logic.Membership.pushValue σ (height p) i := by
      intro i hi
      cases i with
      | zero => rfl
      | succ i => exact same i (by omega)
    simp only [encode, ih bound _ _ equal]

theorem encode_closed (p : OpenTuring.Logic.Membership.Formula) (closed : OpenTuring.Logic.Membership.Closed p) (ρ σ : Nat → Nat) :
    encode ρ p = encode σ p := encode_congr p closed ρ σ (by omega)

theorem eval_encode {V : Type u} (mem : V → V → Prop) (p : OpenTuring.Logic.Membership.Formula)
    (ρ : Nat → Nat) (high : ∀ i, height p ≤ ρ i) (env : Nat → V) :
    OpenTuring.Calculus.CGB2.Named.Semantics.eval mem (encode ρ p) env ↔ OpenTuring.Logic.Membership.eval mem p (env ∘ ρ) := by
  classical
  induction p generalizing ρ env with
  | bot | eq | mem => rfl
  | and p q ip iq | or p q ip iq | imp p q ip iq =>
    have left := ip ρ (fun i => Nat.le_trans (Nat.le_max_left _ _) (high i)) env
    have right := iq ρ (fun i => Nat.le_trans (Nat.le_max_right _ _) (high i)) env
    simp only [encode, OpenTuring.Logic.Membership.eval]
    first
    | exact (OpenTuring.Calculus.CGB2.Named.Semantics.eval_and mem _ _ _).trans (and_congr left right)
    | change (¬_ → _) ↔ _ ∨ _
      rw [left, right]
      tauto
    | exact imp_congr left right
  | all p ih | ex p ih =>
    have lifted : ∀ i, height p ≤ OpenTuring.Logic.Membership.pushValue ρ (height p) i := by
      intro i
      cases i with
      | zero => exact Nat.le_refl _
      | succ i => have := high i; simp only [height] at this; exact Nat.le_of_succ_le this
    have update (v : V) :
        OpenTuring.Store.set env (height p) v ∘ OpenTuring.Logic.Membership.pushValue ρ (height p) =
          OpenTuring.Logic.Membership.pushValue (env ∘ ρ) v := by
      funext i
      cases i with
      | zero => simp [OpenTuring.Logic.Membership.pushValue, OpenTuring.Store.set]
      | succ i =>
        have different : ρ i ≠ height p := by have := high i; simp only [height] at this; omega
        simp [OpenTuring.Logic.Membership.pushValue, OpenTuring.Store.set, different]
    first
    | change (∀ v, _) ↔ ∀ v, _
      apply forall_congr'
      intro v
      simpa only [update v] using ih _ lifted (OpenTuring.Store.set env (height p) v)
    | rw [encode, OpenTuring.Calculus.CGB2.Named.Semantics.eval_ex]
      apply exists_congr
      intro v
      simpa only [update v] using ih _ lifted (OpenTuring.Store.set env (height p) v)

end OpenTuring.Calculus.CGB2.Named.Debruijn
