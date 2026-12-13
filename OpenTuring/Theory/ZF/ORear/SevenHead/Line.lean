module
public import OpenTuring.Theory.ZF.ORear.Internal.CGB2Compile

/-! Structural rules for the well-founded interpretation of an arbitrary
internally coded named formula. Each free variable has its own domain
hypothesis. These rules operate in arbitrary models of first-order PA. -/
@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.SevenHead.CompactProof
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Theory.ZF.ORear.Internal
variable {M : Type} [PAStructure M] [PAModel M]

/-- A proof of the relativized formula from the well-foundedness hypotheses
for exactly its free labels below the fixed bound. -/
def Line (K φ : PAM M) : Prop :=
  NDProvA (ZFAxA (M := M)) (wfMapA K (freeVarsUpToA K φ)) (relKA K φ)

theorem line_definable {n : Nat} {k f : (Fin n → PAM M) → PAM M}
    (hk : PAFunN n k) (hf : PAFunN n f) : PADefN n (fun xs => Line (k xs) (f xs)) :=
  paDef_ndProvA paDef_zfAxA (paFun_wfMapA hk (paFun_freeVarsUpToA hk hf)) (paFun_relKA hk hf)

theorem line_top (K : PAM M) : Line K (fImpA (fBotA M) (fBotA M)) := by
  unfold Line
  rw [relKA_imp,relKA_bot]
  exact ndProvA_topI _ _

theorem line_mp (kS : StagesKitA M) {K φ ψ : PAM M} (hy : freshVarA ψ ≤ K)
    (p : Line K φ) (q : Line K (fImpA φ ψ)) : Line K ψ := by
  let L := freeVarsUpToA K φ
  let S := freeVarsUpToA K ψ
  let Γ := wfMapA K (fListAppendA L S)
  have pp : NDProvA (ZFAxA (M := M)) Γ (relKA K φ) := by
    apply ndProvA_weaken _ p
    intro x hx
    obtain ⟨v,hv,rfl⟩ := (ctxMemA_wfMapA_iff K x _).mp hx
    exact ctxMemA_wfMapA_of ((fListHasA_append_eq_one v L S).mpr (Or.inl hv))
  have qq : NDProvA (ZFAxA (M := M)) Γ (fImpA (relKA K φ) (relKA K ψ)) := by
    rw [←relKA_imp]
    apply ndProvA_weaken _ q
    intro x hx
    obtain ⟨v,hv,rfl⟩ := (ctxMemA_wfMapA_iff K x _).mp hx
    obtain ⟨bound,free⟩ := (fListHasA_freeVarsUpToA_iff _ _ _).mp hv
    rw [hasFreeA_imp,bOrA_eq_one_iff] at free
    apply ctxMemA_wfMapA_of
    apply (fListHasA_append_eq_one v L S).mpr
    rcases free with left | right
    · exact Or.inl ((fListHasA_freeVarsUpToA_iff _ _ _).mpr ⟨bound,
        (hasFreeA_bit v φ).resolve_left left⟩)
    · exact Or.inr ((fListHasA_freeVarsUpToA_iff _ _ _).mpr ⟨bound,
        (hasFreeA_bit v ψ).resolve_left right⟩)
  apply ndDischargeListA kS S (relKA K ψ) L _ _ (ndProvA_impE qq pp)
  · exact fun v hv => ((fListHasA_freeVarsUpToA_iff _ _ _).mp hv).1
  · intro v hv hfree
    have bound := ((fListHasA_freeVarsUpToA_iff _ _ _).mp hv).1
    rw [relKA_hasFree bound _ hy] at hfree
    exact (fListHasA_freeVarsUpToA_iff _ _ _).mpr ⟨bound,hfree⟩

theorem line_gen {K i φ : PAM M} (hi : i < K) (p : Line K φ) : Line K (fAllA i φ) := by
  let Γ := wfMapA K (freeVarsUpToA K (fAllA i φ))
  have h : NDProvA (ZFAxA (M := M)) (fConsA (fWFA K i) Γ) (relKA K φ) := by
    apply ndProvA_weaken _ p
    intro x hx
    obtain ⟨v,hv,rfl⟩ := (ctxMemA_wfMapA_iff K x _).mp hx
    obtain ⟨bound,free⟩ := (fListHasA_freeVarsUpToA_iff _ _ _).mp hv
    rw [ctxMemA_cons_iff]
    by_cases same : v = i
    · exact Or.inl (congrArg (fWFA K) same)
    · right
      refine ctxMemA_wfMapA_of ((fListHasA_freeVarsUpToA_iff _ _ _).mpr ⟨bound,?_⟩)
      rw [hasFreeA_all,bAndA_eq_one_iff,ne_eq,bNotA_zero_iff,not_not,bEqA_zero_iff]
      exact ⟨same,by rw [free]; exact one_ne_zero_pam⟩
  have fresh : CtxFreshA i Γ := by
    apply ctxFreshA_wfMapA hi
    apply fListHasA_freeVarsUpToA_zero
    intro _
    rw [hasFreeA_all_zero]
    exact Or.inl rfl
  unfold Line
  rw [relKA_all]
  exact ndProvA_allI fresh (ndProvA_impI h)

theorem line_bot {K : PAM M} (h : Line K (fBotA M)) :
    NDProvA (ZFAxA (M := M)) 0 (fBotA M) := by
  simpa only [Line,freeVarsUpToA_bot,wfMapA_zero,relKA_bot] using h

end OpenTuring.Theory.ZF.ORear.SevenHead.CompactProof
