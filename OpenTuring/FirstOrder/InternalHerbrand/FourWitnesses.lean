module
public import OpenTuring.FirstOrder.InternalHerbrand.ExistentialInstance
public import OpenTuring.FirstOrder.InternalFreeSubstitution.BoundVariables

/-! Four concrete internal term witnesses for a four-quantifier Herbrand
instance. The language is arbitrary, and the witnesses may be nonstandard
term codes. Only the externally fixed binder count is unfolded. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalHerbrand
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

theorem four_witnesses (p : Bootstrapping.Semiformula V L 4)
    (shape : IsQuantifierFree L p.val) {q : V}
    (h : Instance L (∃¹ ∃¹ ∃¹ ∃¹ p).val q) :
    ∃ arguments : Fin 4 → Bootstrapping.Term V L,
      q = (p.subst arguments).val := by
  obtain ⟨a,ha⟩ := h.typed_existential (∃¹ ∃¹ ∃¹ p)
  simp only [Bootstrapping.Semiformula.substs_ex] at ha
  obtain ⟨b,hb⟩ := ha.typed_existential _
  simp only [Bootstrapping.Semiformula.substs_ex] at hb
  obtain ⟨c,hc⟩ := hb.typed_existential _
  simp only [Bootstrapping.Semiformula.substs_ex] at hc
  obtain ⟨d,hd⟩ := hc.typed_existential _
  have combined :
      ((((p.subst (SemitermVec.q (SemitermVec.q (SemitermVec.q ![a])))).subst
        (SemitermVec.q (SemitermVec.q ![b]))).subst (SemitermVec.q ![c])).subst ![d]) =
      p.subst ![d,c,b,a] := by
    simp [Bootstrapping.Semiformula.substs_substs,SemitermVec.q,
      Bootstrapping.Semiterm.bShift_substs_succ]
    congr 1
    simp only [Matrix.vecCons_inj, and_true, true_and]
    constructor <;> apply Bootstrapping.Semiterm.ext <;>
      simp [Bootstrapping.Semiterm.val_substs,substs_nil a.isSemiterm_zero,
        substs_nil b.isSemiterm_zero,
        OpenTuring.FirstOrder.InternalFreeSubstitution.bound_subst_closed a.isSemiterm_zero,
        OpenTuring.FirstOrder.InternalFreeSubstitution.bound_subst_closed b.isSemiterm_zero]
  rw [combined] at hd
  refine ⟨![d,c,b,a],(hd.eq_of_quantifierFree ?_).symm⟩
  simpa only [IsQuantifierFree,Bootstrapping.Semiformula.val_substs,
    prefixShape_subst p.isSemiformula (SemitermVec.isSemitermVec ![d,c,b,a])] using shape

end OpenTuring.FirstOrder.InternalHerbrand
