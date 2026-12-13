/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Internal.VariableRenaming

/-! Tag-checked formula recursion. The caller supplies the atomic results, recursive
argument and output constructors for implication and universal quantification. Unknown tags have no step. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.PAM

variable {M : Type*} [PAStructure M] [PAModel M]

def formulaStep (c rArg bottom equality membership predicate : PAM M)
    (imp : PAM M → PAM M → PAM M) (quantify : PAM M → PAM M)
    (L : PAM M → PAM M → PAM M → Prop) (res : PAM M) : Prop :=
  (fTagA c = 0 ∧ res = bottom) ∨
  (fTagA c = 1 ∧ res = equality) ∨
  (fTagA c = 2 ∧ res = membership) ∨
  (fTagA c = 3 ∧ res = predicate) ∨
  (fTagA c = 4 ∧ ∃ r₁ r₂ : PAM M, L (fArg1A c) rArg r₁ ∧ L (fArg2A c) rArg r₂ ∧
    res = imp r₁ r₂) ∨
  (fTagA c = 5 ∧ ∃ r₁ : PAM M, L (fArg2A c) rArg r₁ ∧ res = quantify r₁)

variable {bottom equality membership predicate c rArg : PAM M}
variable {imp : PAM M → PAM M → PAM M} {quantify : PAM M → PAM M}

theorem formulaStep_mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : formulaStep c rArg bottom equality membership predicate imp quantify L₁ res) :
    formulaStep c rArg bottom equality membership predicate imp quantify L₂ res := by
  rcases h with h0 | h1 | h2 | h3 | ⟨h4, r₁, r₂, hr₁, hr₂, rfl⟩ | ⟨h5, r₁, hr₁, rfl⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h4))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, r₁, r₂, hm _ _ _ hlt.1 hr₁,
      hm _ _ _ hlt.2 hr₂, rfl⟩))))
  · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using h5))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, r₁, hm _ _ _ hlt.2 hr₁, rfl⟩))))

theorem formulaStep_det {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {r₁ r₂ : PAM M}
    (hd : ∀ c' a' s₁ s₂, c' < c → L₁ c' a' s₁ → L₂ c' a' s₂ → s₁ = s₂)
    (h1 : formulaStep c rArg bottom equality membership predicate imp quantify L₁ r₁)
    (h2 : formulaStep c rArg bottom equality membership predicate imp quantify L₂ r₂) : r₁ = r₂ := by
  rcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ |
      ⟨ht1, a₁, a₂, ha₁, ha₂, rfl⟩ | ⟨ht1, a₁, ha₁, rfl⟩ <;>
  rcases h2 with ⟨ht2, rfl⟩ | ⟨ht2, rfl⟩ | ⟨ht2, rfl⟩ | ⟨ht2, rfl⟩ |
      ⟨ht2, b₁, b₂, hb₁, hb₂, rfl⟩ | ⟨ht2, b₁, hb₁, rfl⟩ <;>
  first
  | rfl
  | (exfalso; have heq := ht1.symm.trans ht2;
     first
     | exact pne01 heq | exact pne01 heq.symm | exact pne02 heq | exact pne02 heq.symm
     | exact pne03 heq | exact pne03 heq.symm | exact pne04 heq | exact pne04 heq.symm
     | exact pne05 heq | exact pne05 heq.symm | exact pne12 heq | exact pne12 heq.symm
     | exact pne13 heq | exact pne13 heq.symm | exact pne14 heq | exact pne14 heq.symm
     | exact pne15 heq | exact pne15 heq.symm | exact pne23 heq | exact pne23 heq.symm
     | exact pne24 heq | exact pne24 heq.symm | exact pne25 heq | exact pne25 heq.symm
     | exact pne34 heq | exact pne34 heq.symm | exact pne35 heq | exact pne35 heq.symm
     | exact pne45 heq | exact pne45 heq.symm)
  | (have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using ht1));
     rw [hd _ _ _ _ hlt.1 ha₁ hb₁, hd _ _ _ _ hlt.2 ha₂ hb₂])
  | (have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
      (fun hz ↦
        fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
        (by simpa only [Nat.cast_ofNat] using ht1));
     rw [hd _ _ _ _ hlt.2 ha₁ hb₁])

/-- Definable operations on the six formula tags. The recursive parameter
can be threaded through both children (renaming) or discarded (translation).
The binder operation receives the parent code, argument and translated body. -/
structure FormulaAlgebra (M : Type*) [PAStructure M] [PAModel M] where
  childArg : PAM M → PAM M → PAM M
  bottom : PAM M → PAM M → PAM M
  equality : PAM M → PAM M → PAM M
  membership : PAM M → PAM M → PAM M
  predicate : PAM M → PAM M → PAM M
  imp : PAM M → PAM M → PAM M
  quantify : PAM M → PAM M → PAM M → PAM M
  childArg_fun : ∀ {k : ℕ} {x y : (Fin k → PAM M) → PAM M},
    PAFunN k x → PAFunN k y → PAFunN k (fun v ↦ childArg (x v) (y v))
  bottom_fun : ∀ {k : ℕ} {x y : (Fin k → PAM M) → PAM M},
    PAFunN k x → PAFunN k y → PAFunN k (fun v ↦ bottom (x v) (y v))
  equality_fun : ∀ {k : ℕ} {x y : (Fin k → PAM M) → PAM M},
    PAFunN k x → PAFunN k y → PAFunN k (fun v ↦ equality (x v) (y v))
  membership_fun : ∀ {k : ℕ} {x y : (Fin k → PAM M) → PAM M},
    PAFunN k x → PAFunN k y → PAFunN k (fun v ↦ membership (x v) (y v))
  predicate_fun : ∀ {k : ℕ} {x y : (Fin k → PAM M) → PAM M},
    PAFunN k x → PAFunN k y → PAFunN k (fun v ↦ predicate (x v) (y v))
  imp_fun : ∀ {k : ℕ} {x y : (Fin k → PAM M) → PAM M},
    PAFunN k x → PAFunN k y → PAFunN k (fun v ↦ imp (x v) (y v))
  quantify_fun : ∀ {k : ℕ} {x y z : (Fin k → PAM M) → PAM M},
    PAFunN k x → PAFunN k y → PAFunN k z → PAFunN k (fun v ↦ quantify (x v) (y v) (z v))

namespace FormulaAlgebra
variable (S : FormulaAlgebra M)

def step (L : PAM M → PAM M → PAM M → Prop) (c arg res : PAM M) : Prop :=
  formulaStep c (S.childArg c arg) (S.bottom c arg) (S.equality c arg)
    (S.membership c arg) (S.predicate c arg) S.imp (S.quantify c arg) L res

theorem mono {L₁ L₂ : PAM M → PAM M → PAM M → Prop} {c arg res : PAM M}
    (hm : ∀ c' a' r', c' < c → L₁ c' a' r' → L₂ c' a' r')
    (h : S.step L₁ c arg res) : S.step L₂ c arg res :=
  formulaStep_mono hm h

/-- Constructor definability yields a recursive graph, total even on
model-internal codes. The tag bound follows from the formula coding. -/
noncomputable def toSpec : TreeRecSpec M where
  Step := S.step
  mono := S.mono
  det := fun hd h₁ h₂ ↦ formulaStep_det hd h₁ h₂
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc := paFun_entryC hfe
    have hfa := paFun_entryArg hfe
    have hfr := paFun_entryRes hfe
    have htag := paFun_fTagA hfc
    have ha1 := paFun_fArg1A hfc
    have ha2 := paFun_fArg2A hfc
    have child := S.childArg_fun hfc hfa
    have hd0 := paDef_and (paDef_eq htag (paFun_const 0)) (paDef_eq hfr (S.bottom_fun hfc hfa))
    have hd1 := paDef_and (paDef_eq htag (paFun_const 1)) (paDef_eq hfr (S.equality_fun hfc hfa))
    have hd2 := paDef_and (paDef_eq htag (paFun_const 2)) (paDef_eq hfr (S.membership_fun hfc hfa))
    have hd3 := paDef_and (paDef_eq htag (paFun_const 3)) (paDef_eq hfr (S.predicate_fun hfc hfa))
    have hd4 := paDef_and (paDef_eq htag (paFun_const 4))
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha1))
          (paFun_weaken (paFun_weaken child)) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken ha2))
            (paFun_weaken (paFun_weaken child)) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (S.imp_fun (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
    have hd5 := paDef_and (paDef_eq htag (paFun_const 5))
      (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_proj 0)) (paFun_weaken (paFun_proj 1))
          (paFun_weaken (paFun_proj 2)) (paFun_weaken hfc) (paFun_weaken ha2)
          (paFun_weaken child) (paFun_proj (Fin.last 3)))
        (paDef_eq (paFun_weaken hfr)
          (S.quantify_fun (paFun_weaken hfc) (paFun_weaken hfa) (paFun_proj (Fin.last 3))))))
    exact paDef_or hd0 (paDef_or hd1 (paDef_or hd2 (paDef_or hd3 (paDef_or hd4 hd5))))
  step_ex c arg ih := by
    rcases tag_cases_six (fTagA_lt_six c) with ht | ht | ht | ht | ht | ht
    · obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_singleton (Step := S.step)
        S.mono c arg (S.bottom c arg) (Or.inl ⟨ht, rfl⟩)
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_singleton (Step := S.step)
        S.mono c arg _ (Or.inr (Or.inl ⟨ht, rfl⟩))
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_singleton (Step := S.step)
        S.mono c arg _ (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩)))
      exact ⟨n, a, d, res, htr, hb⟩
    · obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_singleton (Step := S.step)
        S.mono c arg (S.predicate c arg) (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩))))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg1A c) hlt.1 (S.childArg c arg)
      obtain ⟨n2, a2, d2, r2, ht2, hl2⟩ := ih (fArg2A c) hlt.2 (S.childArg c arg)
      obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_extend2 (Step := S.step)
        S.mono ht1 hl1 ht2 hl2 c arg (S.imp r1 r2) hlt.1 hlt.2
        (fun _ l1 l2 ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, r1, r2, l1, l2, rfl⟩)))))
      exact ⟨n, a, d, res, htr, hb⟩
    · have hlt := fArg_lt_of_fTag_ne_zero (φ := c)
        (fun hz ↦
          fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
          (by simpa only [Nat.cast_ofNat] using ht))
      obtain ⟨n1, a1, d1, r1, ht1, hl1⟩ := ih (fArg2A c) hlt.2 (S.childArg c arg)
      obtain ⟨n, a, d, res, htr, hb, _⟩ := treeTrace_extend1 (Step := S.step)
        S.mono ht1 hl1 c arg (S.quantify c arg r1) hlt.2
        (fun _ l1 ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, r1, l1, rfl⟩)))))
      exact ⟨n, a, d, res, htr, hb⟩

private theorem eval_of_step {c arg res : PAM M}
    (h : S.step (fun x a y ↦ x < c ∧ S.toSpec.eval x a = y) c arg res) :
    S.toSpec.eval c arg = res :=
  S.toSpec.det (L₂ := fun x a y ↦ x < c ∧ S.toSpec.eval x a = y)
    (fun _ _ _ _ _ h₁ h₂ ↦ h₁.2.symm.trans h₂.2) (S.toSpec.spec c arg) h

theorem eval_zero {c : PAM M} (a : PAM M) (h : fTagA c = 0) :
    S.toSpec.eval c a = S.bottom c a :=
  S.eval_of_step (Or.inl ⟨h, rfl⟩)

theorem eval_bot (a : PAM M) :
    S.toSpec.eval (fBotA M) a = S.bottom (fBotA M) a :=
  S.eval_zero a fTagA_zero

theorem eval_eq (a x y : PAM M) :
    S.toSpec.eval (fEqA x y) a = S.equality (fEqA x y) a :=
  S.eval_of_step (Or.inr (Or.inl ⟨fTagA_eq x y, rfl⟩))

theorem eval_mem (a x y : PAM M) :
    S.toSpec.eval (fMemA x y) a = S.membership (fMemA x y) a :=
  S.eval_of_step (Or.inr (Or.inr (Or.inl ⟨fTagA_mem x y, rfl⟩)))

theorem eval_pred (a x y : PAM M) :
    S.toSpec.eval (fPredA x y) a = S.predicate (fPredA x y) a :=
  S.eval_of_step (Or.inr (Or.inr (Or.inr (Or.inl ⟨fTagA_pred x y, rfl⟩))))

theorem eval_imp (a x y : PAM M) :
    S.toSpec.eval (fImpA x y) a =
      S.imp (S.toSpec.eval x (S.childArg (fImpA x y) a))
        (S.toSpec.eval y (S.childArg (fImpA x y) a)) := by
  have h := fArg_lt_of_fTag_ne_zero (φ := fImpA x y)
    (fun hz ↦ fTag_absurd' 0 4 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using fTagA_imp x y))
  apply S.eval_of_step
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨fTagA_imp x y, _, _,
    ⟨h.1, ?_⟩, ⟨h.2, ?_⟩, rfl⟩))))
  · rw [fArg1A_imp]
  · rw [fArg2A_imp]

theorem eval_all (a x y : PAM M) :
    S.toSpec.eval (fAllA x y) a =
      S.quantify (fAllA x y) a (S.toSpec.eval y (S.childArg (fAllA x y) a)) := by
  have h := fArg_lt_of_fTag_ne_zero (φ := fAllA x y)
    (fun hz ↦ fTag_absurd' 0 5 (by simpa only [Nat.cast_zero] using hz)
      (by simpa only [Nat.cast_ofNat] using fTagA_all x y))
  apply S.eval_of_step
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨fTagA_all x y, _, ⟨h.2, ?_⟩, rfl⟩))))
  rw [fArg2A_all]

end FormulaAlgebra
end OpenTuring.ClassicalProof.Arithmetic.Internal
