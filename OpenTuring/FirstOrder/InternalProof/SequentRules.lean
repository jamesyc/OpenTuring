module
public import OpenTuring.FirstOrder.InternalFreeSubstitution.Proofs

/-! Sequent rules for actual internally coded proofs with bounded cut degree. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable {T : Theory L} [T.Δ₁]

namespace DerivableBelow

theorem valid {bound s : V} (h : DerivableBelow T bound s) : IsFormulaSet L s := by
  obtain ⟨d,rfl,proof⟩ := h
  exact proof.derivation.isFormulaSet

theorem derivable {bound s : V} (h : DerivableBelow T bound s) : Derivable T s := by
  obtain ⟨d,seq,proof⟩ := h
  exact ⟨d,seq,proof.derivation⟩

theorem mono {small large s : V} (h : DerivableBelow T small s) (bound : small ≤ large) :
    DerivableBelow T large s := by
  obtain ⟨d,seq,proof⟩ := h
  exact ⟨d,seq,proof.mono bound⟩

theorem em {bound s p : V} (formed : IsFormulaSet L s) (hp : p ∈ s)
    (hn : neg L p ∈ s) : DerivableBelow T bound s :=
  ⟨axL s p,by simp,Ranked.em formed hp hn⟩

theorem verum {bound s : V} (formed : IsFormulaSet L s) (hp : ^⊤ ∈ s) :
    DerivableBelow T bound s := ⟨verumIntro s,by simp,Ranked.verum formed hp⟩

theorem conjunction {bound s p q : V} (formed : IsFormulaSet L s)
    (principal : p ^⋏ q ∈ s) (left : DerivableBelow T bound (insert p s))
    (right : DerivableBelow T bound (insert q s)) : DerivableBelow T bound s := by
  obtain ⟨dl,sql,pl⟩ := left
  obtain ⟨dr,sqr,pr⟩ := right
  exact ⟨andIntro s p q dl dr,by simp,Ranked.conjunction formed principal sql sqr pl pr⟩

theorem disjunction {bound s p q : V} (formed : IsFormulaSet L s)
    (principal : p ^⋎ q ∈ s) (child : DerivableBelow T bound (insert p (insert q s))) :
    DerivableBelow T bound s := by
  obtain ⟨d,seq,proof⟩ := child
  exact ⟨orIntro s p q d,by simp,Ranked.disjunction formed principal seq proof⟩

theorem universal {bound s p : V} (formed : IsFormulaSet L s)
    (principal : ^∀ p ∈ s) (child : DerivableBelow T bound (insert (free L p) (setShift L s))) :
    DerivableBelow T bound s := by
  obtain ⟨d,seq,proof⟩ := child
  exact ⟨allIntro s p d,by simp,Ranked.universal formed principal seq proof⟩

theorem existential {bound s p t : V} (formed : IsFormulaSet L s)
    (principal : ^∃ p ∈ s) (witness : IsTerm L t)
    (child : DerivableBelow T bound (insert (substs1 L t p) s)) :
    DerivableBelow T bound s := by
  obtain ⟨d,seq,proof⟩ := child
  exact ⟨exsIntro s p t d,by simp,Ranked.existential formed principal witness seq proof⟩

theorem weaken {bound s child : V} (formed : IsFormulaSet L s)
    (sub : child ⊆ s) (proof : DerivableBelow T bound child) : DerivableBelow T bound s := by
  obtain ⟨d,seq,proof⟩ := proof
  exact ⟨wkRule s d,by simp,Ranked.weakening formed (by simpa only [seq] using sub) proof⟩

theorem shift {bound s : V} (child : DerivableBelow T bound s) :
    DerivableBelow T bound (setShift L s) := by
  have formed := child.valid.setShift
  obtain ⟨d,seq,proof⟩ := child
  exact ⟨shiftRule (setShift L s) d,by simp,Ranked.shifting formed (by rw [seq]) proof⟩

theorem cut {bound s p : V} (formed : IsFormulaSet L s)
    (degree : formulaComplexity L p < bound)
    (left : DerivableBelow T bound (insert p s))
    (right : DerivableBelow T bound (insert (neg L p) s)) : DerivableBelow T bound s := by
  obtain ⟨dl,sql,pl⟩ := left
  obtain ⟨dr,sqr,pr⟩ := right
  exact ⟨cutRule s p dl dr,by simp,Ranked.cut formed degree sql sqr pl pr⟩

theorem substitute {bound s values offset : V}
    (proof : DerivableBelow (∅ : Theory L) bound s)
    (environment : IsTermVec L (len values) values) :
    DerivableBelow (∅ : Theory L) bound (InternalFreeSubstitution.sequent L values offset s) := by
  obtain ⟨height,annotated⟩ := DerivableAt.of_below proof
  exact (InternalFreeSubstitution.derivableAt_substitution annotated environment).derivableBelow

end DerivableBelow
end OpenTuring.FirstOrder.InternalProof
