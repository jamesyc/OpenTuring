module
public import OpenTuring.FirstOrder.InternalBooleanEvaluation.Laws
public import OpenTuring.FirstOrder.InternalPropositional.Proofs

/-! Internal soundness for quantifier-free cut-free proofs and arbitrary
coded atomic truth tables. The induction ranges over actual derivation codes
inside PA, including nonstandard codes and nonstandard finite sequents. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalBooleanEvaluation.AtomicKey
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.InternalProof OpenTuring.FirstOrder.InternalHerbrand
open OpenTuring.FirstOrder.InternalPropositional
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable (a : AtomicKey L V) (stable : a.ShiftInvariant) (table : V)

include stable in
theorem cutFree_sound {d : V} (proof : CutFree (∅ : Theory L) d)
    (shape : QuantifierFreeSequent L (fstIdx d)) :
    ∃ p ∈ fstIdx d, a.eval table p = 1 := by
  refine cutFree_qf_induction (fun s => ∃ p ∈ s, a.eval table p = 1)
    (by definability) proof shape ?_ ?_ ?_ ?_ ?_ ?_
  · intro s valid p hp hn
    by_cases truth : a.eval table p = 1
    · exact ⟨p,hp,truth⟩
    · exact ⟨neg L p,hn,(a.eval_neg_one table (valid p hp).isUFormula).mpr truth⟩
  · exact fun _ _ hp => ⟨^⊤,hp,a.eval_verum table⟩
  · intro s valid p q hp left right
    have parts := IsSemiformula.and.mp (valid _ hp)
    simp only [mem_bitInsert_iff,or_and_right,exists_or,exists_eq_left] at left right
    rcases left with lp | done
    · rcases right with rq | done
      · refine ⟨p ^⋏ q,hp,?_⟩
        rw [a.eval_and table parts.1.isUFormula parts.2.isUFormula,bitAnd_one_iff]
        exact ⟨lp,rq⟩
      · exact done
    · exact done
  · intro s valid p q hp premise
    have parts := IsSemiformula.or.mp (valid _ hp)
    simp only [mem_bitInsert_iff,or_and_right,exists_or,exists_eq_left] at premise
    rw [← or_assoc] at premise
    rcases premise with either | done
    · refine ⟨p ^⋎ q,hp,?_⟩
      rw [a.eval_or table parts.1.isUFormula parts.2.isUFormula,bitOr_one_iff]
      exact either
    · exact done
  · rintro s _ t sub ⟨p,member,truth⟩
    exact ⟨p,sub member,truth⟩
  · rintro s valid ⟨p,member,truth⟩
    exact ⟨shift L p,shift_mem_setShift member,
      (a.eval_shift table stable (valid p member).isUFormula).trans truth⟩

include stable in
theorem sequent_sound {s : V} (proof : DerivableBelow (∅ : Theory L) 0 s)
    (shape : QuantifierFreeSequent L s) : ∃ p ∈ s, a.eval table p = 1 := by
  obtain ⟨d,rfl,proof⟩ := proof
  exact a.cutFree_sound stable table proof shape

end OpenTuring.FirstOrder.InternalBooleanEvaluation.AtomicKey
