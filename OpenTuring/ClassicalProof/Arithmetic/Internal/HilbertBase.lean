/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Internal.FormulaInduction

/-! Vacuous quantification and self-instantiation for pure codes. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Arithmetic.Internal

open OpenTuring.ClassicalProof.Arithmetic.Translation
open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.Arithmetic.Model

section VacQuant

variable {M : Type*} [PAStructure M] [PAModel M] [J : HilbertTarget M]

theorem cProof_cImp_vacQuant (v a b : PAM M)
    (ha : J.proves (cIA (PAM M) a (cQA (PAM M) v a)))
    (hb : J.proves (cIA (PAM M) b (cQA (PAM M) v b))) :
    J.proves (cIA (PAM M) (cIA (PAM M) a b) (cQA (PAM M) v (cIA (PAM M) a b))) := by
  have hb_to : J.proves (cIA (PAM M) b (cQA (PAM M) v (cIA (PAM M) a b))) :=
    cProof_cComp hb (cProof_cRM v b (cIA (PAM M) a b) (cProof_cK b a))
  have hna_to :
    J.proves (cIA (PAM M) (cIA (PAM M) a (cFA (PAM M))) (cQA (PAM M) v (cIA (PAM M) a b))) :=
    by
    have h1 := cProof_cComp (cProof_mp (cProof_cB _ a (cFA (PAM M))) (cProof_cAxA6 v a))
      (cProof_cDne (cQA (PAM M) v (cIA (PAM M) (cQA (PAM M) v a) (cFA (PAM M)))))
    have h2 := cProof_cComp (cProof_mp (cProof_cB a (cQA (PAM M) v a) (cFA (PAM M))) ha)
      (cProof_mp (cProof_cB' a (cFA (PAM M)) b) (cProof_cExFalso b))
    exact cProof_cComp h1 (cProof_cRM v (cIA (PAM M) (cQA (PAM M) v a) (cFA (PAM M)))
      (cIA (PAM M) a b) h2)
  refine @cProofLP_imp_intro M _ _ J [] _ _
    (cProofLP_mp (cProofLP_of_proof (cProof_cDne (cQA (PAM M) v (cIA (PAM M) a b))))
      (cProofLP_imp_intro ?_))
  have hnb : CProofLP [cIA (PAM M) (cQA (PAM M) v (cIA (PAM M) a b)) (cFA (PAM M)), cIA (PAM M) a b]
      (cIA (PAM M) b (cFA (PAM M))) :=
    cProofLP_imp_intro (cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
      (cProofLP_mp (cProofLP_of_proof hb_to) (cProofLP_head b _)))
  have ha' : CProofLP [cIA (PAM M) (cQA (PAM M) v (cIA (PAM M) a b)) (cFA (PAM M)),
    cIA (PAM M) a b] a :=
    cProofLP_mp (cProofLP_of_proof (cProof_cDne a))
      (cProofLP_imp_intro (cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
        (cProofLP_mp (cProofLP_of_proof hna_to) (cProofLP_head _ _))))
  exact cProofLP_mp hnb (cProofLP_mp (a := a) (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
    ha')

/-- Vacuous quantification `ψ → ∀v.ψ` for pure-`{M'}` codes not using `v`. -/
theorem cProof_cVacQuant (v φ : PAM M) (hp : cPureMemA φ = 1) (hv : cUsesVarA v φ = 0) :
    J.proves (cIA (PAM M) φ (cQA (PAM M) v φ)) := by
  have hdef : PADef1 (fun φ₀ : PAM M ↦ ∀ v₀ : PAM M, cPureMemA φ₀ = 1 → cUsesVarA v₀ φ₀ = 0 →
      J.proves (cIA (PAM M) φ₀ (cQA (PAM M) v₀ φ₀))) := by
    have hbody : PADefN 2 (fun xs : Fin 2 → PAM M ↦ cPureMemA (xs 0) = 1 →
        cUsesVarA (xs 1) (xs 0) = 0 →
        J.proves (cIA (PAM M) (xs 0) (cQA (PAM M) (xs 1) (xs 0)))) :=
      paDef_imp (paDef_eq (paFun_cPureMemA (paFun_proj 0)) (paFun_const 1))
        (paDef_imp (paDef_eq (paFun_cUsesVarA (paFun_proj 1) (paFun_proj 0)) (paFun_const 0))
          (J.defined (paFun_cIA (paFun_proj 0) (paFun_cQA (paFun_proj 1) (paFun_proj 0)))))
    refine paDefN_congr (fun xs ↦ ?_) (paDef_all hbody)
    refine forall_congr' fun v₀ ↦ ?_
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  refine codeA_induction hdef ?_ ?_ ?_ ?_ ?_ φ v hp hv
  · intro c hc v₀ hpc _
    rcases cPureMemA_lt4 hc hpc with rfl | rfl
    · exact cProof_mp (cProof_cK (cQA (PAM M) v₀ 0) 0) (cProof_gen v₀ cProof_zero)
    · have h2 : (2 : PAM M) = cFA (PAM M) := cFA_pam_eqR.symm
      rw [h2]; exact cProof_cExFalso _
  · intro a b iha ihb v₀ hpc hvc
    rcases (cPureMemA_cIA a b).mp hpc with ⟨hpa, hpb⟩
    rcases (cUsesVarA_cIA v₀ a b).mp hvc with ⟨hva, hvb⟩
    exact cProof_cImp_vacQuant v₀ a b (iha v₀ hpa hva) (ihb v₀ hpb hvb)
  · intro z a iha v₀ hpc hvc
    rw [cPureMemA_cQA] at hpc
    rcases (cUsesVarA_cQA v₀ z a).mp hvc with ⟨_, hva⟩
    exact cProof_allVacuity v₀ z a (iha v₀ hpc hva)
  · intro a b v₀ _ hvc
    rcases (cUsesVarA_cMA v₀ a b).mp hvc with ⟨hva, hvb⟩
    exact cProof_cVM v₀ a b hva hvb
  · intro a b v₀ hpc _
    rw [cPureMemA_cEA] at hpc; exact absurd hpc.symm one_ne_zero_pam

theorem cProof_cVacQuant_neg (v ψ : PAM M) (hp : cPureMemA ψ = 1) (hv : cUsesVarA v ψ = 0) :
    J.proves (cIA (PAM M) (cIA (PAM M) ψ (cFA (PAM M))) (cQA (PAM M) v (cIA (PAM M) ψ
      (cFA (PAM M))))) :=
  cProof_cImp_vacQuant v ψ (cFA (PAM M)) (cProof_cVacQuant v ψ hp hv)
    (cProof_cExFalso (cQA (PAM M) v (cFA (PAM M))))

private theorem cProof_cT_aux (x ψ φ : PAM M) (hpφ : cPureMemA φ = 1) (hx : φ ≠ x)
    (h1 : J.proves (cIA (PAM M) ψ (cIA (PAM M) φ (cFA (PAM M)))))
    (h2 : J.proves (cIA (PAM M) (cIA (PAM M) ψ (cFA (PAM M))) φ)) :
    J.proves (cIA (PAM M) (cQA (PAM M) x ψ) ψ) := by
  let F := cFA (PAM M)
  let bin := cQA (PAM M) x (cIA (PAM M) φ (cMA (PAM M) φ x))
  let X := cIA (PAM M) φ (cIA (PAM M) bin F)
  let B := cQA (PAM M) x X
  let P := cHPA (PAM M) φ (φ + 1) x
  have s1 : J.proves (cIA (PAM M) (cQA (PAM M) x (cIA (PAM M) φ F)) bin) :=
    cProof_cRM x (cIA (PAM M) φ F) (cIA (PAM M) φ (cMA (PAM M) φ x))
      (cProof_mp (cProof_cB' φ F (cMA (PAM M) φ x)) (cProof_cExFalso (cMA (PAM M) φ x)))
  have s2 : CProofLP [φ, cQA (PAM M) x (cIA (PAM M) φ F)] (cIA (PAM M) X F) := by
    refine cProofLP_imp_intro ?_
    have hnb : CProofLP [X, φ, cQA (PAM M) x (cIA (PAM M) φ F)] (cIA (PAM M) bin F) :=
      cProofLP_mp (cProofLP_head _ _) (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
    have hb : CProofLP [X, φ, cQA (PAM M) x (cIA (PAM M) φ F)] bin :=
      cProofLP_mp (cProofLP_of_proof s1)
        (cProofLP_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    exact cProofLP_mp hnb hb
  have s3 : J.proves (cIA (PAM M) (cIA (PAM M) X F) (cQA (PAM M) x (cIA (PAM M) B F))) := by
    refine @cProofLP_imp_intro M _ _ J [] _ _ (cProofLP_mp (cProofLP_of_proof (cProof_cDne _))
      (cProofLP_imp_intro ?_))
    exact cProofLP_mp (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
      (cProofLP_mp (cProofLP_of_proof (cProof_cAxA6 x X)) (cProofLP_head _ _))
  have s34 :
    J.proves (cIA (PAM M) (cIA (PAM M) X F) (cQA (PAM M) x (cIA (PAM M) B
    (cIA (PAM M) P F)))) :=
    cProof_cComp s3 (cProof_cRM x (cIA (PAM M) B F) (cIA (PAM M) B (cIA (PAM M) P F))
      (cProof_mp (cProof_cB' B F (cIA (PAM M) P F)) (cProof_cExFalso _)))
  have s14 : CProofLP [φ,
    cQA (PAM M) x (cIA (PAM M) φ F)] (cQA (PAM M) x (cIA (PAM M) B (cIA (PAM M) P F))) :=
    cProofLP_mp (cProofLP_of_proof s34) s2
  have hvac : ∀ c ∈ [φ, cQA (PAM M) x (cIA (PAM M) φ F)],
    J.proves (cIA (PAM M) c (cQA (PAM M) φ c)) := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact cProof_cVacQuant c c hpφ (cUsesVarA_of_le le_rfl)
    · refine cProof_cVacQuant φ _ ?_ ?_
      · rw [cPureMemA_cQA]; exact (cPureMemA_cIA _ _).mpr ⟨hpφ, cPureMemA_cFA⟩
      · exact (cUsesVarA_cQA _ _ _).mpr ⟨hx, (cUsesVarA_cIA _ _ _).mpr ⟨cUsesVarA_of_le le_rfl,
          cUsesVarA_cFA _⟩⟩
  have s15 : CProofLP [φ,
    cQA (PAM M) x (cIA (PAM M) φ F)] (cQA (PAM M) φ (cQA (PAM M) x (cIA (PAM M) B
    (cIA (PAM M) P F)))) :=
    cProofLP_gen_vac φ hvac s14
  have hF : CProofLP [φ,cQA (PAM M) x (cIA (PAM M) φ F)] F :=
    cProofLP_mp (cProofLP_of_proof (cProof_shiftedHull φ (φ+1) x
      (ne_of_lt (lt_succ_self_pam φ)) hx)) s15
  have hF' : J.proves (cIA (PAM M) (cQA (PAM M) x (cIA (PAM M) φ F)) (cIA (PAM M) φ F)) :=
    @cProofLP_imp_intro M _ _ J [] _ _ (cProofLP_imp_intro hF)
  refine @cProofLP_imp_intro M _ _ J [] _ _ (cProofLP_mp (cProofLP_of_proof (cProof_cDne ψ))
    (cProofLP_imp_intro ?_))
  have hqn : CProofLP [cIA (PAM M) ψ F, cQA (PAM M) x ψ] (cQA (PAM M) x (cIA (PAM M) φ F)) :=
    cProofLP_mp (cProofLP_of_proof (cProof_cRM x ψ (cIA (PAM M) φ F) h1))
      (cProofLP_mem (List.Mem.tail _ (List.Mem.head _)))
  have ha : CProofLP [cIA (PAM M) ψ F, cQA (PAM M) x ψ] φ :=
    cProofLP_mp (cProofLP_of_proof h2) (cProofLP_head _ _)
  exact cProofLP_mp (cProofLP_mp (cProofLP_of_proof hF') hqn) ha

/-- Self-instantiation `∀x.ψ → ψ` for every pure-`{M'}` code `ψ`. -/
theorem cProof_cT (x ψ : PAM M) (hp : cPureMemA ψ = 1) :
    J.proves (cIA (PAM M) (cQA (PAM M) x ψ) ψ) := by
  have hpn : cPureMemA (cIA (PAM M) ψ (cFA (PAM M))) = 1 :=
    (cPureMemA_cIA _ _).mpr ⟨hp, cPureMemA_cFA⟩
  by_cases hx : cIA (PAM M) ψ (cFA (PAM M)) = x
  · have hp3 :
      cPureMemA (cIA (PAM M) (cIA (PAM M) (cIA (PAM M) ψ (cFA (PAM M))) (cFA (PAM M)))
      (cFA (PAM M))) = 1 :=
      (cPureMemA_cIA _ _).mpr ⟨(cPureMemA_cIA _ _).mpr ⟨hpn, cPureMemA_cFA⟩, cPureMemA_cFA⟩
    have hne : cIA (PAM M) (cIA (PAM M) (cIA (PAM M) ψ (cFA (PAM M))) (cFA (PAM M))) (cFA (PAM M)) ≠
      x := by
      rw [← hx]
      exact ne_of_gt (lt_trans (left_lt_cIP (cIA (PAM M) ψ (cFA (PAM M))) (cFA (PAM M)))
        (left_lt_cIP (cIA (PAM M) (cIA (PAM M) ψ (cFA (PAM M))) (cFA (PAM M))) (cFA (PAM M))))
    exact cProof_cT_aux x ψ _ hp3 hne
      (cProof_cComp (cProof_cDni ψ) (cProof_cDni (cIA (PAM M) (cIA (PAM M) ψ (cFA (PAM M)))
        (cFA (PAM M)))))
      (cProof_cDni (cIA (PAM M) ψ (cFA (PAM M))))
  · exact cProof_cT_aux x ψ (cIA (PAM M) ψ (cFA (PAM M))) hpn hx (cProof_cDni ψ) (cProof_cId _)

end VacQuant

end OpenTuring.ClassicalProof.Arithmetic.Internal
