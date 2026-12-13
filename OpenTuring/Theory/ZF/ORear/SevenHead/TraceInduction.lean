module
public import OpenTuring.Calculus.SevenHead.Internal.DeltaOne

open OpenTuring.Encoding.Histories (modelTrace modelTrace_cons traceFormula)
open OpenTuring.Encoding.Lists (memberFormula memberFormula_defined modelListTail_lt modelList_reconstruct modelMember modelMemberCode_zero modelMember_cons)

/-! Induction on the original compact verifier's arithmetized proof objects.
The code of the entire proof is available as a bound for every line and
every tail. All recursion is induction in the model, so the conclusion also
applies to its nonstandard proof lists. -/
@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.SevenHead.CompactProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Halting
open OpenTuring.Internal (imp all)
variable {A : Type} [ORingStructure A] [A↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem strong_induction {P : A → Prop} (hP : ℒₒᵣ-predicate P)
    (step : ∀ x, (∀ y < x, P y) → P x) : ∀ x, P x := by
  classical
  obtain ⟨φ, definition⟩ := hP
  have : A↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (fun _ => True) :=
    models_of_subtheory (inferInstance : A↓[ℒₒᵣ] ⊧* 𝗣𝗔)
  let θ : ArithmeticSemiformula A 1 := “x. ∀ y, y < x → !φ y”
  have θeq (z : A) : θ.Eval ![z] id ↔ ∀ y < z, P y := by
    simp [θ, Semiformula.eval_rew, Function.comp_def, Matrix.comp_vecCons']
    apply forall_congr'
    intro x
    apply imp_congr_right
    intro _
    exact definition (fun _ => x)
  have : Inhabited A := Classical.inhabited_of_nonempty'
  have all_lt : ∀ x : A, ∀ y < x, P y := by
    apply InductionScheme.succ_induction (C := fun _ => True) (P := fun x => ∀ y < x, P y)
    · refine ⟨θ.enumerateFVar, Rew.rewriteMap θ.idxOfFVar ▹ θ, trivial, fun x => ?_⟩
      simp [Semiformula.eval_rewriteMap, θeq]
    · simp
    · intro x ih y hy
      rcases lt_or_eq_of_le (le_iff_lt_succ.mpr hy) with h | rfl
      · exact ih y h
      · exact step y ih
  exact fun x => step x (all_lt x)

/-- Fold a line predicate over each internally accepted trace with one
fixed bound. The bound passes through modus ponens and generalization. -/
theorem fold_trace {P : A → Prop} (T : A) (hP : ℒₒᵣ-predicate P)
    (ax : ∀ {x}, x < T → cAxiom x → P x)
    (mp : ∀ {x y}, y < T → P x → P (imp x y) → P y)
    (gen : ∀ {i x}, all i x < T → P x → P (all i x))
    (valid : modelTrace cRule T) {z : A} (occurs : modelMember z T) : P z := by
  suffices h : ∀ p : A, p ≤ T → modelTrace cRule p → ∀ x, modelMember x p → P x from
    h T le_rfl valid z occurs
  apply strong_induction
  · obtain ⟨φ,hφ⟩ := hP
    let t : ArithmeticSemiformula A 1 := Rew.emb ▹ (traceFormula cRuleDef).val
    let m : ArithmeticSemiformula A 2 := Rew.emb ▹ memberFormula.val
    have te (u : Fin 1 → A) : t.Eval u id ↔ modelTrace cRule (u 0) := by
      simpa [t] using (cTrace_defined.iff (v := u))
    have me (u : Fin 2 → A) : m.Eval u id ↔ modelMember (u 0) (u 1) := by
      simpa [m] using (memberFormula_defined.iff (v := u))
    refine ⟨“p. ¬ &T < p → !t p → ∀ x, !m x p → !φ x”, fun u => ?_⟩
    simp [Semiformula.eval_rew, Function.comp_def, Matrix.comp_vecCons', te]
    apply imp_congr_right
    intro _
    apply imp_congr_right
    intro _
    apply forall_congr'
    intro x
    exact imp_congr (me (x :> fun _ => u 0)) (hφ (fun _ => x))
  · intro p ih pBound hp x hx
    have hxT := lt_of_lt_of_le (member_lt p hx) pBound
    by_cases empty : p = 0
    · subst p
      simp [modelMember, modelMemberCode_zero] at hx
    have pos := pos_iff_ne_zero.mpr empty
    have decomp := (modelList_reconstruct p pos).symm
    rw [decomp, modelTrace_cons] at hp
    rw [decomp, modelMember_cons] at hx
    have lt := modelListTail_lt p pos
    have tail := ih _ lt (le_trans lt.le pBound) hp.1
    rcases hx with h | h
    · subst x
      rcases hp.2 with ha | ⟨b,hb,hi⟩ | ⟨i,b,hb,hi⟩
      · exact ax hxT ha
      · exact mp hxT (tail b hb) (tail _ hi)
      · rw [hi] at hxT ⊢
        exact gen hxT (tail b hb)
    · exact tail x h

end OpenTuring.Theory.ZF.ORear.SevenHead.CompactProof
