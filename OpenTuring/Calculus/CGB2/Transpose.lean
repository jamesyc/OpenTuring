/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Internal.FormulaInduction

/-! Recode a CGB2 formula and all its labels in a PA model. The target
uses transposed pairs for implication, quantification and inequality.
Membership keeps its pair order because the atom itself reverses direction.
This is a syntactic involution. Its logical interpretation is separate. -/
@[expose] public section
namespace OpenTuring.Calculus.CGB2.Transpose
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM OpenTuring.ClassicalProof.Arithmetic.Translation
open OpenTuring.Arithmetic.Model

variable {M : Type} [PAStructure M] [PAModel M]

noncomputable def node (tag a b : PAM M) :=
  4 * (if tag = 2 then pairC (PAM M) a b else pairC (PAM M) b a) + tag + 4

def step (L : PAM M → PAM M → PAM M → Prop) (c _arg r : PAM M) : Prop :=
  (c < 4 ∧ r = c) ∨ (4 ≤ c ∧ ∃ a b,
    L (fstC (PAM M) ((c-4)/4)) 0 a ∧ L (sndC (PAM M) ((c-4)/4)) 0 b ∧
    r = node ((c-4)%4) a b)

theorem mono {L K : PAM M → PAM M → PAM M → Prop} {c arg r : PAM M}
    (h : ∀ x y z, x < c → L x y z → K x y z) (hs : step L c arg r) : step K c arg r := by
  rcases hs with small | ⟨hc,a,b,l,r,e⟩
  · exact .inl small
  exact .inr ⟨hc,a,b,h _ _ _ (fstC_sub4_ltR hc) l,h _ _ _ (sndC_sub4_ltR hc) r,e⟩

private theorem node_defined {n : ℕ} {t a b : (Fin n → PAM M) → PAM M}
    (ht : PAFunN n t) (ha : PAFunN n a) (hb : PAFunN n b) :
    PAFunN n (fun v => node (t v) (a v) (b v)) :=
  paFun_add (paFun_add (paFun_mul (paFun_const 4)
    (paFun_ite (paDef_eq ht (paFun_const 2)) (paFun_pairC ha hb) (paFun_pairC hb ha))) ht)
    (paFun_const 4)

noncomputable def spec (M : Type) [PAStructure M] [PAModel M] : TreeRecSpec M where
  Step := step
  mono := mono
  det {_ _ _ _ _ _} det u v := by
    rcases u with ⟨s,e⟩ | ⟨hc,a,b,l,r,e⟩ <;> rcases v with ⟨t,f⟩ | ⟨hd,x,y,u,v,f⟩
    · exact e.trans f.symm
    · exact absurd s (not_lt_of_ge hd)
    · exact absurd t (not_lt_of_ge hc)
    · rw [e,f,det _ _ _ _ (fstC_sub4_ltR hc) l u,det _ _ _ _ (sndC_sub4_ltR hc) r v]
  def3 := by
    let fe := fun xs : Fin 3 → PAM M ↦ mBeta (xs 0) (xs 1) (xs 2)
    have hfe : PAFunN 3 fe := paFun_mBeta (paFun_proj 0) (paFun_proj 1) (paFun_proj 2)
    have hfc : PAFunN 3 (fun xs ↦ entryC (fe xs)) := paFun_entryC hfe
    have hfr : PAFunN 3 (fun xs ↦ entryRes (fe xs)) := paFun_entryRes hfe
    have hsub : PAFunN 3 (fun xs ↦ entryC (fe xs) - 4) := paFun_sub hfc (paFun_const 4)
    have hdiv : PAFunN 3 (fun xs ↦ (entryC (fe xs) - 4) / 4) := paFun_div hsub (paFun_const 4)
    have hp1 : PAFunN 3 (fun xs ↦ fstC (PAM M) ((entryC (fe xs) - 4) / 4)) := PAFunN.ofFinite ((pa_definableFun1_fstC pam_models_PA).comp hdiv.toFinite)
    have hp2 : PAFunN 3 (fun xs ↦ sndC (PAM M) ((entryC (fe xs) - 4) / 4)) := PAFunN.ofFinite ((pa_definableFun1_sndC pam_models_PA).comp hdiv.toFinite)
    have hcpos : PADefN 3 (fun xs ↦ (4 : PAM M) ≤ entryC (fe xs)) :=
      paDef_le (paFun_const 4) hfc
    have hmod : PAFunN 3 (fun xs ↦ (entryC (fe xs) - 4) % 4) := paFun_mod hsub (paFun_const 4)
    have base := paDef_and (paDef_lt hfc (paFun_const 4)) (paDef_eq hfr hfc)
    have branch := paDef_and hcpos
      (paDef_ex (paDef_ex (paDef_and
        (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
          (paFun_weaken (paFun_weaken (paFun_proj 1)))
          (paFun_weaken (paFun_weaken (paFun_proj 2)))
          (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken hp1))
          (paFun_const 0) (paFun_proj (Fin.last 3).castSucc))
        (paDef_and
          (paDef_treeLookup (paFun_weaken (paFun_weaken (paFun_proj 0)))
            (paFun_weaken (paFun_weaken (paFun_proj 1)))
            (paFun_weaken (paFun_weaken (paFun_proj 2)))
            (paFun_weaken (paFun_weaken hfc)) (paFun_weaken (paFun_weaken hp2))
            (paFun_const 0) (paFun_proj (Fin.last 4)))
          (paDef_eq (paFun_weaken (paFun_weaken hfr))
            (node_defined (paFun_weaken (paFun_weaken hmod)) (paFun_proj (Fin.last 3).castSucc) (paFun_proj (Fin.last 4))))))))
    exact paDefN_congr (fun xs => by
      dsimp only [step,fe]
      simp only [Fin.snoc_last,Fin.snoc_castSucc,Fin.init_snoc]
      ) (paDef_or base branch)
  step_ex c arg ih := by
    by_cases hc : c < 4
    · obtain ⟨n,a,b,r,t,e,_⟩ := treeTrace_singleton (Step := step) mono c arg c (.inl ⟨hc,rfl⟩)
      exact ⟨n,a,b,r,t,e⟩
    have big := le_of_not_gt hc
    obtain ⟨_,_,_,x,t1,e1⟩ := ih _ (fstC_sub4_ltR big) 0
    obtain ⟨_,_,_,y,t2,e2⟩ := ih _ (sndC_sub4_ltR big) 0
    obtain ⟨n,a,b,r,t,e,_⟩ := treeTrace_extend2 (Step := step) mono t1 e1 t2 e2 c arg
      (node ((c-4)%4) x y) (fstC_sub4_ltR big) (sndC_sub4_ltR big)
      (fun _ l r => .inr ⟨big,x,y,l,r,rfl⟩)
    exact ⟨n,a,b,r,t,e⟩

noncomputable def code (c : PAM M) := (spec M).eval c 0

theorem defined {n : ℕ} {f : (Fin n → PAM M) → PAM M} (h : PAFunN n f) :
    PAFunN n (fun v => code (f v)) := (spec M).paFun_app h (paFun_const 0)

theorem atom {c : PAM M} (small : c < 4) : code c = c := by
  rcases (spec M).spec c 0 with ⟨_,e⟩ | ⟨big,_⟩
  · exact e
  · exact absurd small (not_lt_of_ge big)

theorem constructor_eq (x y t : PAM M) (lt : t < 4) :
    code (4 * pairC (PAM M) x y + t + 4) = node t (code x) (code y) := by
  let z := 4 * pairC (PAM M) x y + t
  have dm := (div_mod_eq_iff (a := z) (b := 4) (q := pairC (PAM M) x y) (r := t) lt).mpr rfl
  rcases (spec M).spec (z+4) 0 with ⟨small,_⟩ | ⟨_,a,b,⟨_,ea⟩,⟨_,eb⟩,e⟩
  · exact absurd small (not_lt_of_ge (le_of_le_of_eq (le_add_right_pam 4 z) (add_comm _ _)))
  change (spec M).eval (z+4) 0 = _
  rw [e,← ea,← eb,add_sub_cancel_right_pam,dm.1,dm.2,pa_fstC_pairC pam_models_PA,
    pa_sndC_pairC pam_models_PA]
  rfl

theorem code_cIA (a b : PAM M) :
    code (cIA (PAM M) a b) = cIA (PAM M) (code b) (code a) := by
  have small : (0 : PAM M) < 4 := by simpa using natCast_lt_iff (M := M).mpr (by decide : 0 < 4)
  rw [cIA_pam_eqR, cIA_pam_eqR, show 4 * pairC (PAM M) a b + 4 =
    4 * pairC (PAM M) a b + 0 + 4 by ring, constructor_eq _ _ _ small,
    node, ite_eq_right (by simpa using (natCast_inj_pam (M := M)).not.mpr (by decide : (0 : ℕ) ≠ 2) : (0 : PAM M) ≠ 2)]
  ring

theorem code_cQA (a b : PAM M) :
    code (cQA (PAM M) a b) = cQA (PAM M) (code b) (code a) := by
  have small : (1 : PAM M) < 4 := by simpa using natCast_lt_iff (M := M).mpr (by decide : 1 < 4)
  rw [cQA_pam_eqR, cQA_pam_eqR, show 4 * pairC (PAM M) b a + 5 =
    4 * pairC (PAM M) b a + 1 + 4 by ring, constructor_eq _ _ _ small,
    node, ite_eq_right (by simpa using (natCast_inj_pam (M := M)).not.mpr (by decide : (1 : ℕ) ≠ 2) : (1 : PAM M) ≠ 2)]
  ring

theorem code_cMA (a b : PAM M) :
    code (cMA (PAM M) a b) = cMA (PAM M) (code a) (code b) := by
  have small : (2 : PAM M) < 4 := by simpa using natCast_lt_iff (M := M).mpr (by decide : 2 < 4)
  rw [cMA_pam_eqR, cMA_pam_eqR, show 4 * pairC (PAM M) a b + 6 =
    4 * pairC (PAM M) a b + 2 + 4 by ring, constructor_eq _ _ _ small,
    node, ite_eq_left rfl]
  ring

theorem code_cEA (a b : PAM M) :
    code (cEA (PAM M) a b) = cEA (PAM M) (code b) (code a) := by
  have small : (3 : PAM M) < 4 := by simpa using natCast_lt_iff (M := M).mpr (by decide : 3 < 4)
  rw [cEA_pam_eqR, cEA_pam_eqR, show 4 * pairC (PAM M) a b + 7 =
    4 * pairC (PAM M) a b + 3 + 4 by ring, constructor_eq _ _ _ small,
    node, ite_eq_right (by simpa using (natCast_inj_pam (M := M)).not.mpr (by decide : (3 : ℕ) ≠ 2) : (3 : PAM M) ≠ 2)]
  ring

theorem involutive (x : PAM M) : code (code x) = x := by
  have pred : PADef1 (fun a : PAM M => code (code a) = a) :=
    paDef_eq (defined (defined (paFun_proj 0))) (paFun_proj 0)
  refine strong_ind1 pred (fun c ih => ?_) x
  by_cases small : c < 4
  · rw [atom small, atom small]
  have big := le_of_not_gt small
  have l := ih _ (fstC_sub4_ltR big)
  have r := ih _ (sndC_sub4_ltR big)
  rcases code_casesA big with ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩ <;>
    rw [e] <;> simp only [code_cIA,code_cQA,code_cMA,code_cEA,l,r]

theorem injective : Function.Injective (code (M := M)) :=
  Function.LeftInverse.injective involutive

end OpenTuring.Calculus.CGB2.Transpose
