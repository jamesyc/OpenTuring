module
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic
@[expose] public section

/-! Transport of internal sequent derivations over arbitrary effective signatures.
The parameter `x` is a supply of fresh variable indices. Shifting advances it
by one. Logical connectives, weakening and cut share one induction. The
interpretation supplies its own quantified-introduction and axiom steps. -/
namespace OpenTuring.Logic.ProofTransfer

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable] {T : Theory L} [T.Δ₁]

/-- `Derivation.induction1` for Π2 predicates. -/
theorem derivation_induction (P : V → Prop) (hP : 𝚷ᴬ_[1 + 1]-Predicate P)
    {d} (hd : Derivation T d)
    (hAxL : ∀ s, IsFormulaSet L s → ∀ p ∈ s, neg L p ∈ s → P (axL s p))
    (hVerumIntro : ∀ s, IsFormulaSet L s → ^⊤ ∈ s → P (verumIntro s))
    (hAnd : ∀ s, IsFormulaSet L s → ∀ p q dp dq, p ^⋏ q ∈ s →
      DerivationOf T dp (insert p s) → DerivationOf T dq (insert q s) →
      P dp → P dq → P (andIntro s p q dp dq))
    (hOr : ∀ s, IsFormulaSet L s → ∀ p q d, p ^⋎ q ∈ s → DerivationOf T d (insert p (insert q s)) →
      P d → P (orIntro s p q d))
    (hAll : ∀ s, IsFormulaSet L s → ∀ p d, ^∀ p ∈ s →
      DerivationOf T d (insert (free L p) (setShift L s)) →
      P d → P (allIntro s p d))
    (hExs : ∀ s, IsFormulaSet L s → ∀ p t d, ^∃ p ∈ s → IsTerm L t →
      DerivationOf T d (insert (substs1 L t p) s) →
      P d → P (exsIntro s p t d))
    (hWk : ∀ s, IsFormulaSet L s → ∀ d, fstIdx d ⊆ s → Derivation T d →
      P d → P (wkRule s d))
    (hShift : ∀ s, IsFormulaSet L s → ∀ d, s = setShift L (fstIdx d) → Derivation T d →
      P d → P (shiftRule s d))
    (hCut : ∀ s, IsFormulaSet L s → ∀ p d₁ d₂, DerivationOf T d₁ (insert p s) →
      DerivationOf T d₂ (insert (neg L p) s) →
      P d₁ → P d₂ → P (cutRule s p d₁ d₂))
    (hRoot : ∀ s, IsFormulaSet L s → ∀ p, p ∈ s → p ∈ T.Δ₁Class → P (axm s p)) : P d := by
  have key : ∀ d : V, Derivation T d → P d := by
    refine InductionOnHierarchy.order_induction_sigma 𝚷 (1 + 1)
      (P := fun d => Derivation T d → P d)
      (.imp (Derivation.definable' (T := T) (Γ := 𝚺) (m := 1)) hP) ?_
    intro d ih hd
    rcases hd.case with ⟨hds,
      (⟨s, p, rfl, hps, hnps⟩ | ⟨s, rfl, hs⟩ |
        ⟨s, p, q, dp, dq, rfl, hpq, h₁, h₂⟩ | ⟨s, p, q, d, rfl, hpq, h⟩ |
        ⟨s, p, d, rfl, hp, h⟩ | ⟨s, p, t, d, rfl, hp, ht, h⟩ |
        ⟨s, d, rfl, h, hC⟩ | ⟨s, d, rfl, h, hC⟩ |
        ⟨s, p, d₁, d₂, rfl, h₁, h₂⟩ | ⟨s, p, rfl, hs, hT⟩)⟩
    · exact hAxL s (by simpa using hds) p hps hnps
    · exact hVerumIntro s (by simpa using hds) hs
    · exact hAnd s (by simpa using hds) p q dp dq hpq h₁ h₂ (ih dp (by simp) h₁.2)
        (ih dq (by simp) h₂.2)
    · exact hOr s (by simpa using hds) p q d hpq h (ih d (by simp) h.2)
    · exact hAll s (by simpa using hds) p d hp h (ih d (by simp) h.2)
    · exact hExs s (by simpa using hds) p t d hp ht h (ih d (by simp) h.2)
    · exact hWk s (by simpa using hds) d h hC (ih d (by simp) hC)
    · exact hShift s (by simpa using hds) d h hC (ih d (by simp) hC)
    · exact hCut s (by simpa using hds) p d₁ d₂ h₁ h₂ (ih d₁ (by simp) h₁.2)
        (ih d₂ (by simp) h₂.2)
    · exact hRoot s (by simpa using hds) p hs hT
  exact key d hd

end

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Read a closed formula and a sequent at a fresh index in the target.
The sequent may carry additional hypotheses, such as a marker guard. -/
structure SequentMap (Source Target : Language) [Source.Encodable] [Source.LORDefinable]
    [Target.Encodable] [Target.LORDefinable] (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  formula : V → V → V
  image : V → V → V
  definedImage : 𝚺ᴬ₁-Function₂ image
  formulaSet x {s} : IsFormulaSet Source s → IsFormulaSet Target (image x s)
  member x {p s} : p ∈ s → formula x p ∈ image x s
  insert_iff x p s y : y ∈ image x (insert p s) ↔ y ∈ insert (formula x p) (image x s)
  mono x {s t} : s ⊆ t → image x s ⊆ image x t
  shift_iff x {s} : IsFormulaSet Source s → ∀ y, y ∈ image (x+1) (setShift Source s) ↔
    y ∈ setShift Target (image x s)
  truth x : formula x ^⊤ = ^⊤
  negation x {p} : IsFormula Source p → formula x (neg Source p) = neg Target (formula x p)
  conjunction x {p q} : IsFormula Source p → IsFormula Source q →
    formula x (p ^⋏ q) = formula x p ^⋏ formula x q
  disjunction x {p q} : IsFormula Source p → IsFormula Source q →
    formula x (p ^⋎ q) = formula x p ^⋎ formula x q

variable {S D : Language} [S.Encodable] [S.LORDefinable] [D.Encodable] [D.LORDefinable]

/-- The three rules that depend on the particular interpretation and theories. -/
structure IntroRules (F : SequentMap S D V) (T : Theory S) [T.Δ₁] (U : Theory D) [U.Δ₁] : Prop where
  axiom_step x s p : IsFormulaSet S s → p ∈ s → p ∈ T.Δ₁Class → Derivable U (F.image x s)
  forall_step x s p : IsFormulaSet S s → ^∀ p ∈ s →
    Derivable U (F.image (x+1) (insert (free S p) (setShift S s))) → Derivable U (F.image x s)
  exists_step x s p t : IsFormulaSet S s → ^∃ p ∈ s → IsTerm S t →
    Derivable U (F.image x (insert (substs1 S t p) s)) → Derivable U (F.image x s)

theorem SequentMap.derivation (F : SequentMap S D V) {T : Theory S} [T.Δ₁] {U : Theory D} [U.Δ₁]
    (rules : IntroRules F T U) {d : V} (hd : Derivation T d) :
    ∀ x, d ≤ x → Derivable U (F.image x (fstIdx d)) := by
  have generic (image : V → V → V) (hi : 𝚺ᴬ₁-Function₂ image) :
      𝚷ᴬ_[1+1]-Predicate (fun d : V => ∀ x, d ≤ x → Derivable U (image x (fstIdx d))) := by
    have : 𝚷ᴬ_[1+1]-Predicate (Derivable (V := V) U) := .of_lt Derivable.definable (by simp)
    have : 𝚷ᴬ_[1+1]-Function₂ image := .of_lt hi (by simp)
    have : 𝚺ᴬ_[1+1]-Function₂ image := .of_lt hi (by simp)
    definability
  refine derivation_induction (T := T)
    (fun d => ∀ x, d ≤ x → Derivable U (F.image x (fstIdx d)))
    (generic F.image F.definedImage) hd ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s hs p hp hn x _
    simp only [fstIdx_axL]
    refine Derivable.em (F.formulaSet x hs) (F.formula x p) (F.member x hp) ?_
    rw [← F.negation x (hs p hp)]
    exact F.member x hn
  · intro s hs ht x _
    simp only [fstIdx_verumIntro]
    exact Derivable.verum (F.formulaSet x hs) (F.truth x ▸ F.member x ht)
  · intro s hs p q dp dq hpq hp hq ihp ihq x hx
    simp only [fstIdx_andIntro]
    obtain ⟨ap, aq⟩ := IsSemiformula.and.mp (hs _ hpq)
    refine Derivable.and_m (F.conjunction x ap aq ▸ F.member x hpq) ?_ ?_
    · exact Derivable.ofSetEq (F.insert_iff x p s)
        (by simpa [hp.1] using ihp x (le_trans (le_of_lt (by simp)) hx))
    · exact Derivable.ofSetEq (F.insert_iff x q s)
        (by simpa [hq.1] using ihq x (le_trans (le_of_lt (by simp)) hx))
  · intro s hs p q d₀ hpq hd₀ ih x hx
    simp only [fstIdx_orIntro]
    obtain ⟨ap, aq⟩ := IsSemiformula.or.mp (hs _ hpq)
    refine Derivable.or_m (F.disjunction x ap aq ▸ F.member x hpq) ?_
    refine Derivable.ofSetEq (fun y => ?_)
      (by simpa [hd₀.1] using ih x (le_trans (le_of_lt (by simp)) hx))
    rw [F.insert_iff, mem_bitInsert_iff, mem_bitInsert_iff, mem_bitInsert_iff, F.insert_iff,
      mem_bitInsert_iff]
  · intro s hs p d₀ hp hd₀ ih x hx
    simp only [fstIdx_allIntro]
    apply rules.forall_step x s p hs hp
    simpa [hd₀.1] using ih (x+1) (le_trans (le_of_lt (by simp)) (le_trans hx (by simp)))
  · intro s hs p t d₀ hp ht hd₀ ih x hx
    simp only [fstIdx_exsIntro]
    apply rules.exists_step x s p t hs hp ht
    simpa [hd₀.1] using ih x (le_trans (le_of_lt (by simp)) hx)
  · intro s hs d₀ sub _ ih x hx
    simp only [fstIdx_wkRule]
    exact Derivable.wk (F.formulaSet x hs) (F.mono x sub) (ih x (le_trans (le_of_lt (by simp)) hx))
  · intro s hs d₀ eq hd₀ ih x hx
    simp only [fstIdx_shiftRule]
    have pos : d₀ < x := lt_of_lt_of_le (by simp) hx
    rcases zero_or_succ x with rfl | ⟨x, rfl⟩
    · simp at pos
    · simpa [eq] using Derivable.ofSetEq (fun y => (F.shift_iff x hd₀.isFormulaSet y).symm)
        (Derivable.shift (ih x (le_iff_lt_succ.mpr pos)))
  · intro s hs p d₁ d₂ hd₁ hd₂ ih₁ ih₂ x hx
    simp only [fstIdx_cutRule]
    have hp := hd₁.isFormulaSet p (mem_bitInsert_iff.mpr (Or.inl rfl))
    refine Derivable.cut (F.formula x p) (Derivable.ofSetEq (F.insert_iff x p s)
      (by simpa [hd₁.1] using ih₁ x (le_trans (le_of_lt (by simp)) hx))) ?_
    rw [← F.negation x hp]
    exact Derivable.ofSetEq (F.insert_iff x (neg S p) s)
      (by simpa [hd₂.1] using ih₂ x (le_trans (le_of_lt (by simp)) hx))
  · intro s hs p hp hT x _
    simp only [fstIdx_axm]
    exact rules.axiom_step x s p hs hp hT

end OpenTuring.Logic.ProofTransfer
