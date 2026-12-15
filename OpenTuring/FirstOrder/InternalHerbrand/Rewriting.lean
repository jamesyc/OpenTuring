module
public import OpenTuring.FirstOrder.InternalHerbrand.Shape

/-! Existential-prefix shape is invariant under the actual coded term
substitutions and free-variable shifts. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalHerbrand
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

@[simp] theorem prefixShape_shift {p : V} :
    IsUFormula L p → prefixShape L (shift L p) = prefixShape L p := by
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · definability
  · intro k r v hr hv; simp [hr,hv]
  · intro k r v hr hv; simp [hr,hv]
  · simp
  · simp
  · intro p q hp hq ihp ihq; simp [hp,hq,ihp,ihq]
  · intro p q hp hq ihp ihq; simp [hp,hq,ihp,ihq]
  · intro p hp _; simp [hp]
  · intro p hp ihp; simp [hp,ihp]

theorem prefixShape_subst {n p : V} (hp : IsSemiformula L n p) {m w : V} :
    IsSemitermVec L n m w → prefixShape L (subst L w p) = prefixShape L p := by
  revert m w
  apply IsSemiformula.pi1_structural_induction ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro n k r v hr hv m w hw
    rw [prefixShape_rel hr hv.isUTerm,substs_rel hr hv.isUTerm,
      prefixShape_rel hr (hw.termSubstVec hv).isUTerm]
  · intro n k r v hr hv m w hw
    rw [prefixShape_nrel hr hv.isUTerm,substs_nrel hr hv.isUTerm,
      prefixShape_nrel hr (hw.termSubstVec hv).isUTerm]
  · intro n m w hw; rw [substs_verum]
  · intro n m w hw; rw [substs_falsum]
  · intro n p q hp hq ihp ihq m w hw
    rw [substs_and hp.isUFormula hq.isUFormula,
      prefixShape_and (hp.subst hw).isUFormula (hq.subst hw).isUFormula,
      ihp hw,ihq hw,prefixShape_and hp.isUFormula hq.isUFormula]
  · intro n p q hp hq ihp ihq m w hw
    rw [substs_or hp.isUFormula hq.isUFormula,
      prefixShape_or (hp.subst hw).isUFormula (hq.subst hw).isUFormula,
      ihp hw,ihq hw,prefixShape_or hp.isUFormula hq.isUFormula]
  · intro n p hp ihp m w hw
    rw [substs_all hp.isUFormula,prefixShape_all (hp.subst hw.qVec).isUFormula,
      prefixShape_all hp.isUFormula]
  · intro n p hp ihp m w hw
    rw [substs_ex hp.isUFormula,prefixShape_exs (hp.subst hw.qVec).isUFormula,
      ihp hw.qVec,prefixShape_exs hp.isUFormula]

theorem prefixShape_substs1 {p : V} (hp : IsSemiformula L 1 p) {m t : V}
    (ht : IsSemiterm L m t) : prefixShape L (substs1 L t p) = prefixShape L p := by
  unfold substs1
  exact prefixShape_subst hp (IsSemitermVec.singleton.mpr ht)

@[simp] theorem quantifierFree_shift {p : V} (hp : IsUFormula L p) :
    IsQuantifierFree L (shift L p) ↔ IsQuantifierFree L p := by
  simp [IsQuantifierFree,hp]

@[simp] theorem existentialPrefix_shift {p : V} (hp : IsUFormula L p) :
    IsExistentialPrefix L (shift L p) ↔ IsExistentialPrefix L p := by
  simp [IsExistentialPrefix,hp]

theorem existentialPrefix_substs1 {p : V} (hp : IsSemiformula L 1 p)
    {m t : V} (ht : IsSemiterm L m t) :
    IsExistentialPrefix L (substs1 L t p) ↔ IsExistentialPrefix L p := by
  simp only [IsExistentialPrefix,prefixShape_substs1 hp ht]

end OpenTuring.FirstOrder.InternalHerbrand
