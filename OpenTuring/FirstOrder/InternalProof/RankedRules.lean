module
public import OpenTuring.FirstOrder.InternalProof.CutRank

/-! Rule constructors for actual internal derivations with a cut-degree bound. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable {T : Theory L} [T.Δ₁]

namespace Ranked

theorem em {bound s p : V} (valid : IsFormulaSet L s) (hp : p ∈ s)
    (hn : neg L p ∈ s) : Ranked T bound (axL s p) := by
  apply Restricted.leaf (permitted := CutAllowed.axL _ _ _)
  exact ⟨by simpa using valid,Or.inl ⟨s,p,rfl,hp,hn⟩⟩

theorem verum {bound s : V} (valid : IsFormulaSet L s) (hp : ^⊤ ∈ s) :
    Ranked T bound (verumIntro s) := by
  apply Restricted.leaf (permitted := CutAllowed.verum _ _)
  refine ⟨by simpa using valid,?_⟩
  disj 2
  exact ⟨s,rfl,hp⟩

theorem conjunction {bound s p q left right : V} (valid : IsFormulaSet L s)
    (principal : p ^⋏ q ∈ s) (sl : fstIdx left = insert p s)
    (sr : fstIdx right = insert q s) (hl : Ranked T bound left) (hr : Ranked T bound right) :
    Ranked T bound (andIntro s p q left right) := by
  apply Restricted.binary hl hr (permitted := CutAllowed.andIntro _ _ _ _ _ _)
  refine ⟨by simpa using valid,?_⟩
  disj 3
  exact ⟨s,p,q,left,right,rfl,principal,⟨sl,by simp⟩,⟨sr,by simp⟩⟩

theorem disjunction {bound s p q child : V} (valid : IsFormulaSet L s)
    (principal : p ^⋎ q ∈ s) (seq : fstIdx child = insert p (insert q s))
    (h : Ranked T bound child) : Ranked T bound (orIntro s p q child) := by
  apply Restricted.unary h (permitted := CutAllowed.orIntro _ _ _ _ _)
  refine ⟨by simpa using valid,?_⟩
  disj 4
  exact ⟨s,p,q,child,rfl,principal,seq,by simp⟩

theorem universal {bound s p child : V} (valid : IsFormulaSet L s)
    (principal : ^∀ p ∈ s) (seq : fstIdx child = insert (free L p) (setShift L s))
    (h : Ranked T bound child) : Ranked T bound (allIntro s p child) := by
  apply Restricted.unary h (permitted := CutAllowed.allIntro _ _ _ _)
  refine ⟨by simpa using valid,?_⟩
  disj 5
  exact ⟨s,p,child,rfl,principal,seq,by simp⟩

theorem existential {bound s p term child : V} (valid : IsFormulaSet L s)
    (principal : ^∃ p ∈ s) (formed : IsTerm L term)
    (seq : fstIdx child = insert (substs1 L term p) s)
    (h : Ranked T bound child) : Ranked T bound (exsIntro s p term child) := by
  apply Restricted.unary h (permitted := CutAllowed.exsIntro _ _ _ _ _)
  refine ⟨by simpa using valid,?_⟩
  disj 6
  exact ⟨s,p,term,child,rfl,principal,formed,seq,by simp⟩

theorem weakening {bound s child : V} (valid : IsFormulaSet L s)
    (sub : fstIdx child ⊆ s) (h : Ranked T bound child) : Ranked T bound (wkRule s child) := by
  apply Restricted.unary h (permitted := CutAllowed.weakening _ _ _)
  refine ⟨by simpa using valid,?_⟩
  disj 7
  exact ⟨s,child,rfl,sub,by simp⟩

theorem shifting {bound s child : V} (valid : IsFormulaSet L s)
    (seq : s = setShift L (fstIdx child)) (h : Ranked T bound child) :
    Ranked T bound (shiftRule s child) := by
  apply Restricted.unary h (permitted := CutAllowed.shifting _ _ _)
  refine ⟨by simpa using valid,?_⟩
  disj 8
  exact ⟨s,child,rfl,seq,by simp⟩

theorem cut {bound s p left right : V} (valid : IsFormulaSet L s)
    (small : formulaComplexity L p < bound)
    (sl : fstIdx left = insert p s) (sr : fstIdx right = insert (neg L p) s)
    (hl : Ranked T bound left) (hr : Ranked T bound right) :
    Ranked T bound (cutRule s p left right) := by
  apply Restricted.binary hl hr (permitted := (CutAllowed.cut _ _ _ _ _).mpr small)
  refine ⟨by simpa using valid,?_⟩
  disj 9
  exact ⟨s,p,left,right,rfl,⟨sl,by simp⟩,⟨sr,by simp⟩⟩

theorem nonlogical {bound s p : V} (valid : IsFormulaSet L s)
    (principal : p ∈ s) (axiom_mem : p ∈ T.Δ₁Class) : Ranked T bound (axm s p) := by
  apply Restricted.leaf (permitted := CutAllowed.nonlogical _ _ _)
  refine ⟨by simpa using valid,?_⟩
  disj 10
  exact ⟨s,p,rfl,principal,axiom_mem⟩

/-- Every actual internal derivation has some internal bound on all its cuts.
The argument is definable induction on the original proof, and covers
nonstandard proof codes. -/
theorem exists_bound {d : V} (h : Derivation T d) : ∃ bound, Ranked T bound d := by
  have predicate : ℒₒᵣ-predicate (fun d : V => ∃ bound, Ranked T bound d) := by
    let := ranked_defined (T := T) (V := V)
    definability
  apply OpenTuring.ArithmeticModel.derivation_induction predicate h
  · intro s valid p hp hn
    exact ⟨0,em valid hp hn⟩
  · intro s valid hp
    exact ⟨0,verum valid hp⟩
  · intro s valid p q left right principal sl sr ihl ihr
    obtain ⟨bl,hl⟩ := ihl
    obtain ⟨br,hr⟩ := ihr
    exact ⟨max bl br,conjunction valid principal sl.1 sr.1
      (hl.mono (le_max_left _ _)) (hr.mono (le_max_right _ _))⟩
  · intro s valid p q child principal seq ih
    obtain ⟨bound,hb⟩ := ih
    exact ⟨bound,disjunction valid principal seq.1 hb⟩
  · intro s valid p child principal seq ih
    obtain ⟨bound,hb⟩ := ih
    exact ⟨bound,universal valid principal seq.1 hb⟩
  · intro s valid p term child principal formed seq ih
    obtain ⟨bound,hb⟩ := ih
    exact ⟨bound,existential valid principal formed seq.1 hb⟩
  · intro s valid child sub _ ih
    obtain ⟨bound,hb⟩ := ih
    exact ⟨bound,weakening valid sub hb⟩
  · intro s valid child seq _ ih
    obtain ⟨bound,hb⟩ := ih
    exact ⟨bound,shifting valid seq hb⟩
  · intro s valid p left right sl sr ihl ihr
    obtain ⟨bl,hl⟩ := ihl
    obtain ⟨br,hr⟩ := ihr
    refine ⟨max (max bl br) (formulaComplexity L p+1),
      cut valid ?_ sl.1 sr.1 (hl.mono ?_) (hr.mono ?_)⟩
    · exact lt_of_lt_of_le (by simp) (le_max_right _ _)
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · intro s valid p principal axiom_mem
    exact ⟨0,nonlogical valid principal axiom_mem⟩

end Ranked
end OpenTuring.FirstOrder.InternalProof
