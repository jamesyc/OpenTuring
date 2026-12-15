module
public import OpenTuring.Arithmetic.Interpretation.Companion
public import OpenTuring.Arithmetic.Interpretation.StandardSemantics

@[expose] public section
namespace OpenTuring.Arithmetic.Interpretation.Companion
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
variable {Target : Language} [Target.Encodable] [Target.LORDefinable]
variable {V A : Type} [Nonempty V] [Tarski.Structure Target V] [ORingStructure A]

/-- Interpret a closed arithmetic sentence using its internal marker translation.
One valid marker suffices if every marked reading uses the same arithmetic model. -/
theorem models_translated {ι : Interp Target} (pr : V → A)
    (marked : ∃ e : V, ι.mark.Evalb ![e])
    (read : ∀ e : V, ι.mark.Evalb ![e] → Reads ι e pr) (φ : ArithmeticSentence) :
    V↓[Target] ⊧ translatedSentence ι φ ↔ A↓[ℒₒᵣ] ⊧ φ := by
  let f := fun _ : Nat => Classical.arbitrary V
  have shape : V↓[Target] ⊧ translatedSentence ι φ ↔ (kaxP ι φ).Eval ![] f := by
    rw [translatedSentence_spec,models_iff,Semiformula.eval_emb]
  rw [shape]
  simp only [kaxP, Semiformula.eval_all, LogicalConnective.HomClass.map_or,
    LogicalConnective.Prop.or_eq, LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.neg_eq]
  have marker (e : V) : (tplFor ι.mark (![Semiterm.bvar 0] : Fin 1 → Semiterm Target Nat 1)).Eval ![e] f ↔
      ι.mark.Evalb ![e] := by simp [GraphInputSemantics.eval_template, Matrix.vec_single_eq_const]
  have value (e : V) (he : ι.mark.Evalb ![e]) :
      (Jx ι #0 (Rew.castLE (by simp : 0 ≤ 1) ▹ (Rewriting.emb φ : Proposition ℒₒᵣ))).Eval ![e] f ↔
        A↓[ℒₒᵣ] ⊧ φ := by
    rw [eval_Jx (read e he) _ (#0) ![e] f (by simp)]
    simp [Semiformula.eval_castLE, Semiformula.eval_emb, models_iff, Semiformula.Realize, Matrix.empty_eq]
  constructor
  · intro allMarks
    obtain ⟨e,he⟩ := marked
    exact (value e he).mp ((allMarks e).resolve_left (not_not.mpr ((marker e).mpr he)))
  · intro h e
    by_cases he : ι.mark.Evalb ![e]
    · exact Or.inr ((value e he).mpr h)
    · exact Or.inl (he ∘ (marker e).mp)

end OpenTuring.Arithmetic.Interpretation.Companion
