module

public import OpenTuring.Theory.ZF.ORear.Internal.StagesAndHull

/-! Relativized proofs of all ordinary logical heads of the old verifier.
Formula and variable codes range over the full carrier of each PA model. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.SevenHead.CraigHeads
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Theory.ZF.ORear.Internal OpenTuring.Arithmetic.Model
variable {M : Type} [PAStructure M] [PAModel M]

noncomputable abbrev quant (K x φ : PAM M) := fAllA x (fImpA (fWFA K x) φ)
noncomputable def memCode (x y : PAM M) :=
  if x = 0 ∧ y = 0 then fBotA M else fMemA x y
local notation "P" => NDProvA (ZFAxA (M := M))

/-- Eliminate an existentially bound universal premise at a well-founded variable. -/
theorem head1 {K d φ Γ : PAM M} (wf : P Γ (fWFA K d)) :
    P Γ (fImpA (fNegA (quant K d (fNegA (quant K d φ)))) φ) := by
  have fixed : P 0 (fImpA (fNegA (quant K d φ)) (quant K d (fNegA (quant K d φ)))) := by
    refine ndProvA_impI (ndProvA_allI (fun p hp => ?_) (ndProvA_impI hyp1A))
    rcases (ctxMemA_cons_iff _ _ _).mp hp with rfl | h
    · simp only [hasFreeA_neg, quant, hasFreeA_all_zero]; exact Or.inl trivial
    · exact ((ctxMemA_zero_iff _).mp h).elim
  apply ndProvA_impI
  apply ndProvA_impE _ (weaken1A wf)
  apply ndProvA_allE_same_any paDef_zfAxA _
  apply ndProvA_byContra
  exact ndProvA_notE hyp1A (ndProvA_impE (ndProvA_weaken_nil _ fixed) hyp0A)

/-- Swap two relativized universal quantifiers. -/
theorem head2 (K d a φ : PAM M) (hd : d < K) (ha : a < K) :
    P 0 (fImpA (quant K d (quant K a φ)) (quant K a (quant K d φ))) := by
  unfold quant
  by_cases had : a = d
  · subst had; exact ndProvA_id _ 0 _
  · refine ndProvA_impI (ndProvA_allI (fun ψ hψ ↦ ?_) (ndProvA_impI (ndProvA_allI (fun ψ hψ ↦ ?_)
        (ndProvA_impI ?_))))
    · rcases (ctxMemA_cons_iff _ _ _).mp hψ with rfl | h0
      · simp only [hasFreeA_all_zero, hasFreeA_imp_zero]
        exact Or.inr ⟨fWFA_hasFree had ha, Or.inl trivial⟩
      · exact ((ctxMemA_zero_iff _).mp h0).elim
    · rcases (ctxMemA_cons_iff _ _ _).mp hψ with rfl | hψ'
      · exact fWFA_hasFree (Ne.symm had) hd
      · rcases (ctxMemA_cons_iff _ _ _).mp hψ' with rfl | h0
        · simp only [hasFreeA_all_zero]; exact Or.inl trivial
        · exact ((ctxMemA_zero_iff _).mp h0).elim
    · exact ndProvA_impE (ndProvA_allE_same_any paDef_zfAxA _
          (ndProvA_impE (ndProvA_allE_same_any paDef_zfAxA _ hyp2A) hyp0A)) hyp1A

/-- The old falsity code overlaps the atom `0 ∈ 0`. -/
theorem mem_equiv {K x y Γ : PAM M} (hk : 0 < K)
    (wf : x = 0 → y = 0 → P Γ (fWFA K 0)) : P Γ (fIffA (memCode x y) (fMemA x y)) := by
  by_cases h : x = 0 ∧ y = 0
  · rcases h with ⟨rfl,rfl⟩
    simp only [memCode, and_self, ↓reduceIte]
    exact ndProvA_iffI (ndProvA_efq _ _ _) (ndProvA_impE (stagesKitA.notSelf Γ K 0 hk) (wf rfl rfl))
  · rw [memCode, ite_eq_right h]
    exact ndProvA_iffI (ndProvA_id _ _ _) (ndProvA_id _ _ _)

/-- Equality substitution on the left of membership, in the verifier's premise order. -/
theorem head3 {K h d a Γ : PAM M} (hk : 0 < K) (wf : P Γ (fWFA K d)) :
    P Γ (fImpA (memCode h d) (fImpA (fEqA h a) (memCode a d))) := by
  have ih := mem_equiv (x := h) (y := d) hk (fun _ ed => ed ▸ wf)
  have ia := mem_equiv (x := a) (y := d) hk (fun _ ed => ed ▸ wf)
  refine ndProvA_impI (ndProvA_impI ?_)
  apply ndProvA_impE (weaken1A (weaken1A (ndProvA_iffE2 ia)))
  exact ndProvA_impE (ndProvA_impE (ndProvA_eqMemL _ _ h a d) hyp0A)
    (ndProvA_impE (weaken1A (weaken1A (ndProvA_iffE1 ih))) hyp1A)

/-- Equality substitution on the right of membership. -/
theorem head4 {K h d a Γ : PAM M} (hk : 0 < K) (wf : P Γ (fWFA K a)) :
    P Γ (fImpA (fEqA h d) (fImpA (memCode a h) (memCode a d))) := by
  have ih := mem_equiv (x := a) (y := h) hk (fun ea _ => ea ▸ wf)
  have id := mem_equiv (x := a) (y := d) hk (fun ea _ => ea ▸ wf)
  refine ndProvA_impI (ndProvA_impI ?_)
  apply ndProvA_impE (weaken1A (weaken1A (ndProvA_iffE2 id)))
  exact ndProvA_impE (ndProvA_impE (ndProvA_eqMemR _ _ h d a) hyp1A)
    (ndProvA_impE (weaken1A (weaken1A (ndProvA_iffE1 ih))) hyp0A)

/-- A well-founded individual witnesses its own equality. -/
theorem head5 {K d h Γ : PAM M} (hd : d < K) (hh : h < K) (wf : P Γ (fWFA K h)) :
    P Γ (fNegA (quant K d (fNegA (fEqA h d)))) := by
  refine ndProvA_impI ?_
  have hb1 : hasBoundA d (fImpA (fWFA K d) (fNegA (fEqA h d))) = 0 := by
    simp only [hasBoundA_imp_zero, hasBoundA_neg, hasBoundA_eq, fWFA_hasBound hd, and_self]
  have hb2 : hasBoundA h (fImpA (fWFA K d) (fNegA (fEqA h d))) = 0 := by
    simp only [hasBoundA_imp_zero, hasBoundA_neg, hasBoundA_eq, fWFA_hasBound hh, and_self]
  have he := ndProvA_allE (x := d) (y := h) hb1 hb2 (hyp0A (Ax := ZFAxA (M := M)) (Γ := Γ))
  rw [substA_imp, fWFA_subst_self h hd, substA_neg, substA_eq, ite_eq_left (rfl : d = d), ite_self] at he
  exact ndProvA_notE (ndProvA_impE he (weaken1A wf)) (ndProvA_eqRefl _ _ h)

/-- Distribution of the relativized universal quantifier over implication. -/
theorem head6 (K d φ ψ : PAM M) :
    P 0 (fImpA (quant K d φ) (fImpA (quant K d (fImpA φ ψ)) (quant K d ψ))) := by
  refine ndProvA_impI (ndProvA_impI (ndProvA_allI (fun p hp => ?_) (ndProvA_impI ?_)))
  · rcases (ctxMemA_cons_iff _ _ _).mp hp with rfl | hp
    · exact hasFreeA_all_zero.mpr (Or.inl rfl)
    · rcases (ctxMemA_cons_iff _ _ _).mp hp with rfl | h0
      · exact hasFreeA_all_zero.mpr (Or.inl rfl)
      · exact ((ctxMemA_zero_iff _).mp h0).elim
  · exact ndProvA_impE (ndProvA_impE (ndProvA_allE_same_any paDef_zfAxA _ hyp1A) hyp0A)
      (ndProvA_impE (ndProvA_allE_same_any paDef_zfAxA _ hyp2A) hyp0A)

/-- The `rho8` classical propositional schema for arbitrary internal formulas. -/
theorem rho8 (a b c u Γ : PAM M) :
    P Γ (fImpA (fImpA (fImpA c u) a) (fImpA (fImpA a c) (fImpA b c))) := by
  refine ndProvA_impI (ndProvA_impI (ndProvA_impI (ndProvA_byContra ?_)))
  exact ndProvA_notE hyp0A (ndProvA_impE hyp2A (ndProvA_impE hyp3A
    (ndProvA_impI (ndProvA_absurd hyp0A hyp1A))))

end OpenTuring.Theory.ZF.ORear.SevenHead.CraigHeads
