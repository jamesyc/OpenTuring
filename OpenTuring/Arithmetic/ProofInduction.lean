module
public import OpenTuring.Arithmetic.FullInduction
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic
@[expose] public section

namespace OpenTuring.ArithmeticModel
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable] {T : Theory L} [T.Δ₁]

/-- Elimination of an actual internal derivation into any first-order
definable invariant. Full PA removes a complexity restriction on the
interpreted target proof system. -/
theorem derivation_induction {P : V → Prop} (defined : ℒₒᵣ-predicate P)
    {d : V} (proof : Derivation T d)
    (hAxL : ∀ s, IsFormulaSet L s → ∀ p ∈ s, neg L p ∈ s → P (axL s p))
    (hVerum : ∀ s, IsFormulaSet L s → ^⊤ ∈ s → P (verumIntro s))
    (hAnd : ∀ s, IsFormulaSet L s → ∀ p q dp dq, p ^⋏ q ∈ s →
      DerivationOf T dp (insert p s) → DerivationOf T dq (insert q s) →
      P dp → P dq → P (andIntro s p q dp dq))
    (hOr : ∀ s, IsFormulaSet L s → ∀ p q d, p ^⋎ q ∈ s →
      DerivationOf T d (insert p (insert q s)) → P d → P (orIntro s p q d))
    (hAll : ∀ s, IsFormulaSet L s → ∀ p d, ^∀ p ∈ s →
      DerivationOf T d (insert (free L p) (setShift L s)) → P d → P (allIntro s p d))
    (hExs : ∀ s, IsFormulaSet L s → ∀ p t d, ^∃ p ∈ s → IsTerm L t →
      DerivationOf T d (insert (substs1 L t p) s) → P d → P (exsIntro s p t d))
    (hWk : ∀ s, IsFormulaSet L s → ∀ d, fstIdx d ⊆ s → Derivation T d → P d → P (wkRule s d))
    (hShift : ∀ s, IsFormulaSet L s → ∀ d, s = setShift L (fstIdx d) →
      Derivation T d → P d → P (shiftRule s d))
    (hCut : ∀ s, IsFormulaSet L s → ∀ p d₁ d₂, DerivationOf T d₁ (insert p s) →
      DerivationOf T d₂ (insert (neg L p) s) → P d₁ → P d₂ → P (cutRule s p d₁ d₂))
    (hAx : ∀ s, IsFormulaSet L s → ∀ p, p ∈ s → p ∈ T.Δ₁Class → P (axm s p)) : P d := by
  have invariant : ℒₒᵣ-predicate (fun x : V => Derivation T x → P x) := by
    letI := defined
    definability
  refine order_induction invariant (fun x ih hx => ?_) d proof
  rcases hx.case with ⟨valid,
    (⟨s,p,rfl,hp,hn⟩ | ⟨s,rfl,hp⟩ | ⟨s,p,q,dp,dq,rfl,hp,hdp,hdq⟩ |
    ⟨s,p,q,d,rfl,hp,hd⟩ | ⟨s,p,d,rfl,hp,hd⟩ | ⟨s,p,t,d,rfl,hp,ht,hd⟩ |
    ⟨s,d,rfl,sub,hd⟩ | ⟨s,d,rfl,eq,hd⟩ | ⟨s,p,d₁,d₂,rfl,h₁,h₂⟩ |
    ⟨s,p,rfl,hp,mem⟩)⟩
  · exact hAxL s (by simpa using valid) p hp hn
  · exact hVerum s (by simpa using valid) hp
  · exact hAnd s (by simpa using valid) p q dp dq hp hdp hdq
      (ih dp (by simp) hdp.2) (ih dq (by simp) hdq.2)
  · exact hOr s (by simpa using valid) p q d hp hd (ih d (by simp) hd.2)
  · exact hAll s (by simpa using valid) p d hp hd (ih d (by simp) hd.2)
  · exact hExs s (by simpa using valid) p t d hp ht hd (ih d (by simp) hd.2)
  · exact hWk s (by simpa using valid) d sub hd (ih d (by simp) hd)
  · exact hShift s (by simpa using valid) d eq hd (ih d (by simp) hd)
  · exact hCut s (by simpa using valid) p d₁ d₂ h₁ h₂
      (ih d₁ (by simp) h₁.2) (ih d₂ (by simp) h₂.2)
  · exact hAx s (by simpa using valid) p hp mem

end OpenTuring.ArithmeticModel
