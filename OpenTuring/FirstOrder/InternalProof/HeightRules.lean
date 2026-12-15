module
public import OpenTuring.FirstOrder.InternalProof.HeightConstruction

/-! Sequent-level rules retaining an internal cut bound and proof height. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable (T : Theory L) [T.Δ₁]

/-- An actual internally coded proof with a specified cut bound and height. -/
def DerivableAt (bound height sequent : V) : Prop :=
  ∃ d, fstIdx d = sequent ∧ HasHeight T (CutAllowed L bound) height d

variable {T}

theorem derivableAt_defined (bound : V) : ℒₒᵣ-relation (DerivableAt T bound) := by
  let := cutAllowed_defined (V := V) (L := L)
  have allowed : ℒₒᵣ-predicate (CutAllowed L bound) := by definability
  let := hasHeight_defined (T := T) allowed
  unfold DerivableAt
  definability

namespace DerivableAt

theorem valid {bound height s : V} (h : DerivableAt T bound height s) : IsFormulaSet L s := by
  obtain ⟨d,rfl,proof⟩ := h
  exact proof.derivation.case.1

theorem derivableBelow {bound height s : V} (h : DerivableAt T bound height s) :
    DerivableBelow T bound s := by
  obtain ⟨d,seq,proof⟩ := h
  let := cutAllowed_defined (V := V) (L := L)
  exact ⟨d,seq,proof.restricted (by definability)⟩

theorem of_below {bound s : V} (h : DerivableBelow T bound s) :
    ∃ height, DerivableAt T bound height s := by
  obtain ⟨d,seq,proof⟩ := h
  let := cutAllowed_defined (V := V) (L := L)
  exact ⟨d,d,seq,HasHeight.of_restricted (by definability) proof⟩

theorem mono_height {bound small large s : V} (h : DerivableAt T bound small s)
    (less : small ≤ large) : DerivableAt T bound large s := by
  obtain ⟨d,seq,proof⟩ := h
  exact ⟨d,seq,proof.monotone less⟩

theorem em {bound height s p : V} (formed : IsFormulaSet L s) (hp : p ∈ s)
    (hn : neg L p ∈ s) : DerivableAt T bound height s := by
  refine ⟨axL s p,by simp,?_⟩
  apply HasHeight.leaf (permitted := CutAllowed.axL _ _ _)
  exact ⟨by simpa using formed,Or.inl ⟨s,p,rfl,hp,hn⟩⟩

theorem verum {bound height s : V} (formed : IsFormulaSet L s) (hp : ^⊤ ∈ s) :
    DerivableAt T bound height s := by
  refine ⟨verumIntro s,by simp,?_⟩
  apply HasHeight.leaf (permitted := CutAllowed.verum _ _)
  refine ⟨by simpa using formed,?_⟩
  disj 2
  exact ⟨s,rfl,hp⟩

theorem conjunction {bound height hl hr s p q : V} (formed : IsFormulaSet L s)
    (principal : p ^⋏ q ∈ s) (left : DerivableAt T bound hl (insert p s))
    (right : DerivableAt T bound hr (insert q s)) (sl : hl < height) (sr : hr < height) :
    DerivableAt T bound height s := by
  obtain ⟨dl,sql,pl⟩ := left
  obtain ⟨dr,sqr,pr⟩ := right
  refine ⟨andIntro s p q dl dr,by simp,?_⟩
  apply HasHeight.binary pl pr sl sr (permitted := CutAllowed.andIntro _ _ _ _ _ _)
  refine ⟨by simpa using formed,?_⟩
  disj 3
  exact ⟨s,p,q,dl,dr,rfl,principal,⟨sql,by simp⟩,⟨sqr,by simp⟩⟩

theorem disjunction {bound height hc s p q : V} (formed : IsFormulaSet L s)
    (principal : p ^⋎ q ∈ s) (child : DerivableAt T bound hc (insert p (insert q s)))
    (small : hc < height) : DerivableAt T bound height s := by
  obtain ⟨d,seq,proof⟩ := child
  refine ⟨orIntro s p q d,by simp,?_⟩
  apply HasHeight.unary proof small (permitted := CutAllowed.orIntro _ _ _ _ _)
  refine ⟨by simpa using formed,?_⟩
  disj 4
  exact ⟨s,p,q,d,rfl,principal,seq,by simp⟩

theorem universal {bound height hc s p : V} (formed : IsFormulaSet L s)
    (principal : ^∀ p ∈ s) (child : DerivableAt T bound hc (insert (free L p) (setShift L s)))
    (small : hc < height) : DerivableAt T bound height s := by
  obtain ⟨d,seq,proof⟩ := child
  refine ⟨allIntro s p d,by simp,?_⟩
  apply HasHeight.unary proof small (permitted := CutAllowed.allIntro _ _ _ _)
  refine ⟨by simpa using formed,?_⟩
  disj 5
  exact ⟨s,p,d,rfl,principal,seq,by simp⟩

theorem existential {bound height hc s p t : V} (formed : IsFormulaSet L s)
    (principal : ^∃ p ∈ s) (witness : IsTerm L t)
    (child : DerivableAt T bound hc (insert (substs1 L t p) s))
    (small : hc < height) : DerivableAt T bound height s := by
  obtain ⟨d,seq,proof⟩ := child
  refine ⟨exsIntro s p t d,by simp,?_⟩
  apply HasHeight.unary proof small (permitted := CutAllowed.exsIntro _ _ _ _ _)
  refine ⟨by simpa using formed,?_⟩
  disj 6
  exact ⟨s,p,t,d,rfl,principal,witness,seq,by simp⟩

theorem weakening {bound height hc s child : V} (formed : IsFormulaSet L s)
    (sub : child ⊆ s) (proof : DerivableAt T bound hc child) (small : hc < height) :
    DerivableAt T bound height s := by
  obtain ⟨d,seq,proof⟩ := proof
  refine ⟨wkRule s d,by simp,?_⟩
  apply HasHeight.unary proof small (permitted := CutAllowed.weakening _ _ _)
  refine ⟨by simpa using formed,?_⟩
  disj 7
  exact ⟨s,d,rfl,by simpa only [seq] using sub,by simp⟩

theorem shifting {bound height hc s : V} (child : DerivableAt T bound hc s)
    (small : hc < height) : DerivableAt T bound height (setShift L s) := by
  have formed := child.valid.setShift
  obtain ⟨d,seq,proof⟩ := child
  refine ⟨shiftRule (setShift L s) d,by simp,?_⟩
  apply HasHeight.unary proof small (permitted := CutAllowed.shifting _ _ _)
  refine ⟨by simpa using formed,?_⟩
  disj 8
  exact ⟨setShift L s,d,rfl,by rw [seq],by simp⟩

theorem cut {bound height hl hr s p : V} (formed : IsFormulaSet L s)
    (degree : formulaComplexity L p < bound)
    (left : DerivableAt T bound hl (insert p s))
    (right : DerivableAt T bound hr (insert (neg L p) s))
    (sl : hl < height) (sr : hr < height) : DerivableAt T bound height s := by
  obtain ⟨dl,sql,pl⟩ := left
  obtain ⟨dr,sqr,pr⟩ := right
  refine ⟨cutRule s p dl dr,by simp,?_⟩
  apply HasHeight.binary pl pr sl sr (permitted := (CutAllowed.cut _ _ _ _ _).mpr degree)
  refine ⟨by simpa using formed,?_⟩
  disj 9
  exact ⟨s,p,dl,dr,rfl,⟨sql,by simp⟩,⟨sqr,by simp⟩⟩

end DerivableAt
end OpenTuring.FirstOrder.InternalProof
