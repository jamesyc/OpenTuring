module
public import OpenTuring.Theory.ZF.ORear.Internal.StagesAndHull
public import OpenTuring.Theory.ZF.ORear.Internal.Interpretation

/-! Compile the unpointed hull schema of the seven-head checker using the
cumulative-stage hull theorem of the O’Rear interpretation. All parameters,
including the matrix syntax, are codes inside the given PA model. -/
@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.SevenHead.Calibration.Hull
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Theory.ZF.ORear.Internal

variable {M : Type} [PAStructure M] [PAModel M]
local notation "N" => PAM M
local notation "Der" => NDProvA (ZFAxA (M := M))
noncomputable abbrev qall (K i p : N) := fAllA i (fImpA (fWFA K i) p)

private theorem hyp₀ {Γ p : N} : Der (fConsA p Γ) p := ndProvA_hyp (ctxMemA_head _ _)
private theorem lift₁ {Γ p q : N} (h : Der Γ p) : Der (fConsA q Γ) p :=
  ndProvA_weaken (ctxSubsetA_cons_tail _ _) h
private theorem hyp₁ {Γ p q : N} : Der (fConsA p (fConsA q Γ)) q := lift₁ hyp₀
private theorem hyp₂ {Γ p q r : N} : Der (fConsA p (fConsA q (fConsA r Γ))) r := lift₁ hyp₁

private noncomputable abbrev EquivF (p q : N) := Der 0 (fIffA p q)
private theorem reflF (p : N) : EquivF p p := ndProvA_iffRefl _ _ _
private theorem quantCongr (K i : N) {p q : N} (e : EquivF p q) :
    EquivF (qall K i p) (qall K i q) :=
  ndProvA_allCongr (ctxFreshA_zero _) (ndProvA_impCongr (reflF _) e)
private theorem negCongr {p q : N} (e : EquivF p q) : EquivF (fNegA p) (fNegA q) :=
  ndProvA_impCongr e (reflF _)
private theorem dni {Γ p : N} (h : Der Γ p) : Der Γ (fNegA (fNegA p)) :=
  ndProvA_impI (ndProvA_impE hyp₀ (lift₁ h))
private theorem doubleNeg (p : N) : EquivF p (fNegA (fNegA p)) :=
  ndProvA_iffI (ndProvA_impI (dni hyp₀)) (ndProvA_dne _ _ _)

private theorem contraposition (p q : N) :
    EquivF (fImpA p q) (fImpA (fNegA q) (fNegA p)) := by
  refine ndProvA_iffI (ndProvA_impI (ndProvA_impI (ndProvA_impI ?_)))
    (ndProvA_impI (ndProvA_impI (ndProvA_impE (ndProvA_dne _ _ _) (ndProvA_impI ?_))))
  · exact ndProvA_impE hyp₁ (ndProvA_impE hyp₂ hyp₀)
  · exact ndProvA_impE (ndProvA_impE hyp₂ hyp₀) hyp₁

private theorem exchange (p q : N) :
    EquivF (fImpA p (fNegA q)) (fImpA q (fNegA p)) := by
  exact ndProvA_iffI
    (ndProvA_impI (ndProvA_impI (ndProvA_impI (ndProvA_impE (ndProvA_impE hyp₂ hyp₀) hyp₁))))
    (ndProvA_impI (ndProvA_impI (ndProvA_impI (ndProvA_impE (ndProvA_impE hyp₂ hyp₀) hyp₁))))

/-- The old code R, with the ordinary positive membership convention. -/
noncomputable def covered (K a d φ : N) : N :=
  qall K d (fImpA (qall K d (fImpA (fMemA d a) φ)) φ)

noncomputable def closed (K a d h φ : N) : N :=
  qall K d (fImpA (qall K h (fImpA
    (qall K h (fImpA (gTmplSubA K a d h) (covered K a d φ))) φ)) (fNegA (fMemA d a)))

noncomputable def core (K a d h φ : N) : N :=
  qall K a (fImpA (covered K a d φ) (fNegA (closed K a d h φ)))

private theorem covered_equiv (K a d φ : N) :
    EquivF (covered K a d φ) (gTmplBA K a d (fNegA φ)) := by
  apply quantCongr
  exact ndProvA_iffTrans (contraposition _ φ) (ndProvA_impCongr (reflF _)
    (negCongr (quantCongr K d (contraposition _ φ))))

private theorem closed_equiv (K a d h φ : N) :
    EquivF (closed K a d h φ) (gTmplPA K a d h (fNegA φ)) := by
  apply quantCongr
  exact ndProvA_impCongr (quantCongr K h (ndProvA_impCongr (quantCongr K h
    (ndProvA_impCongr (reflF _) (covered_equiv K a d φ))) (doubleNeg φ))) (reflF _)

private theorem core_equiv (K a d h φ : N) :
    EquivF (core K a d h φ) (gTmplCoreA K a d h (fNegA φ)) := by
  apply quantCongr
  exact ndProvA_iffTrans (exchange _ _) (ndProvA_impCongr (closed_equiv K a d h φ)
    (negCongr (covered_equiv K a d φ)))

/-- The seven-head core cannot hold, relative to a well-founded value for
the free source label. The witness hull template is applied to the negated matrix. -/
theorem not_core (K a d h φ : N) (had : a ≠ d) (hah : a ≠ h)
    (bound : max a (max d h) + 8 ≤ K)
    (fresh : ∀ v : N, a ≤ v → v < K → hasFreeA v φ = 0) :
    Der (fConsA (fWFA K h) 0) (fNegA (core K a d h φ)) := by
  have hφ (v : N) (av : a ≤ v) (vk : v < K) : hasFreeA v (fNegA φ) = 0 := by
    simp [fNegA, hasFreeA_imp, fresh v av vk, bOrA]
  have stock := gT_template_provableA (stagesKitA (M := M)) (hullWFStmtA (M := M))
    K a d h (fNegA φ) had hah bound hφ
  have template := ndProvA_impE (ndProvA_weaken_nil _ stock)
    (hyp₀ (p := fWFA K h) (Γ := (0 : N)))
  apply ndProvA_impI
  refine ndProvA_impE (lift₁ template) (ndProvA_impI (ndProvA_impI ?_))
  exact ndProvA_impE (ndProvA_weaken_nil _ (ndProvA_iffE1 (core_equiv K a d h φ))) hyp₂

private theorem vac (K i p : N) (fresh : hasFreeA i p = 0) : Der 0 (fImpA p (qall K i p)) :=
  ndProvA_impI (ndProvA_allI ((ctxFreshA_cons_iff _ _ _).mpr ⟨fresh,ctxFreshA_zero _⟩)
    (ndProvA_impI hyp₁))

/-- Assemble the old gated axiom. Its two antecedents may contain any
atoms free of the hull variable, including the distinguished false code. -/
theorem gate (K a d h φ e m : N) (had : a ≠ d) (hah : a ≠ h)
    (bound : max a (max d h) + 8 ≤ K)
    (fresh : ∀ v : N, a ≤ v → v < K → hasFreeA v φ = 0)
    (he : hasFreeA a e = 0) (hm : hasFreeA a m = 0) :
    Der (fConsA (fWFA K h) 0) (fNegA (fImpA (fImpA e (qall K a e))
      (fImpA (fImpA m (qall K a m)) (core K a d h φ)))) := by
  apply ndProvA_impI
  exact ndProvA_impE (lift₁ (not_core K a d h φ had hah bound fresh))
    (ndProvA_impE (ndProvA_impE hyp₀ (ndProvA_weaken_nil _ (vac K a e he)))
      (ndProvA_weaken_nil _ (vac K a m hm)))

end OpenTuring.Theory.ZF.ORear.SevenHead.Calibration.Hull
