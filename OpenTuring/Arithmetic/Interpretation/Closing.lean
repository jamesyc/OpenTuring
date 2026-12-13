module
public import OpenTuring.Arithmetic.Interpretation.ExStep
@[expose] public section
/-! # Closing off the marker

`stage_one` leaves a `U`-derivation of `¬Mark &x`. A one-formula sequent `{shift θ}` gives
`{θ}` (quantify the unused variable vacuously, then instantiate), so `¬Mark &x` descends to
`¬Mark &0`; then `∀e ¬Mark e` and the axiom `∃e Mark e` refute `U`. -/
namespace OpenTuring.Arithmetic.Interpretation
open OpenTuring.FirstOrder.InternalQuantifiers
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {Target : Language} [Target.Encodable] [Target.LORDefinable]

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] [OpenTuring.FirstOrder.RelationalLanguage Target V]

omit [OpenTuring.FirstOrder.RelationalLanguage Target V] in
lemma subst_closed_fml {p m u : V} (hp : IsFormula Target p) (hu : IsSemitermVec Target 1 m u) :
    subst Target u p = p := by
  have e0 : subst Target 0 p = p := subst_eq_self hp (by simp) (by simp)
  calc subst Target u p = subst Target u (subst Target 0 p) := by rw [e0]
    _ = subst Target (termSubstVec Target 0 u 0) p := substs_substs hp hu (by simp)
    _ = p := by simp [e0]

omit [OpenTuring.FirstOrder.RelationalLanguage Target V] in
lemma singleton_formulaSet {p : V} (hp : IsFormula Target p) : IsFormulaSet Target (insert p (0 : V)) := by
  intro y hy
  rcases mem_bitInsert_iff.mp hy with rfl | hy
  · exact hp
  · simp at hy

omit [OpenTuring.FirstOrder.RelationalLanguage Target V] in
lemma setShift_zero : setShift Target (0 : V) = 0 :=
  mem_ext fun y => by simp [mem_setShift_iff]

variable {U : Theory Target} [U.Δ₁]

omit [FirstOrder.RelationalLanguage Target V] in
/-- `{shift θ}` gives `{θ}`. -/
lemma unshift₁ {θ : V} (hθ : IsFormula Target θ) (h : Derivable U (insert (shift Target θ) (0 : V))) :
    Derivable U (insert θ (0 : V)) := by
  have h1 : IsSemiformula Target 1 θ := semiformula_mono hθ (by simp)
  have hw : IsSemitermVec Target 1 0 (^&0 ∷ (0 : V)) := by
    rw [show (1 : V) = 0 + 1 by simp]; simp
  have hfree : free Target θ = shift Target θ := by
    rw [free, substs1]; exact subst_closed_fml hθ.shift hw
  have hall : Derivable U (insert (^∀ θ) (0 : V)) :=
    Derivable.all h1 (by simpa [hfree, setShift_zero] using h)
  have hn : IsFormula Target (neg Target θ) := IsSemiformula.neg_iff.mpr hθ
  have hsub : substs1 Target (^&0) (neg Target θ) = neg Target θ := by
    rw [substs1]; exact subst_closed_fml hn hw
  have hS : IsFormulaSet Target (insert (neg Target θ) (insert θ (0 : V))) := by
    intro y hy
    rcases mem_bitInsert_iff.mp hy with rfl | hy
    · exact hn
    · exact singleton_formulaSet hθ y hy
  have hd : Derivable U (insert (^∃ (neg Target θ)) (insert θ (0 : V))) :=
    Derivable.exs (t := ^&0) (IsSemiformula.neg_iff.mpr h1) (by simp) (by
      rw [hsub]; exact Derivable.em hS θ (mem_bitInsert_iff.mpr (Or.inr (mem_bitInsert_iff.mpr (Or.inl rfl))))
        (mem_bitInsert_iff.mpr (Or.inl rfl)))
  have hS₂ : IsFormulaSet Target (insert (^∀ θ) (insert θ (0 : V))) := by
    intro y hy
    rcases mem_bitInsert_iff.mp hy with rfl | hy
    · simpa using h1
    · exact singleton_formulaSet hθ y hy
  refine Derivable.cut (^∀ θ) (Derivable.wk hS₂ ?_ hall) (by simpa [h1.isUFormula] using hd)
  intro y hy
  rcases mem_bitInsert_iff.mp hy with rfl | hy
  · simp
  · simp at hy

end

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] [OpenTuring.FirstOrder.RelationalLanguage Target V] (ι : Interp Target)
variable {U : Theory Target} [U.Δ₁]

omit [OpenTuring.FirstOrder.RelationalLanguage Target V] in
lemma markAt_free : free Target (neg Target (markAt ι (^#0 : V))) = neg Target (markAt ι (^&0 : V)) := by
  have hm : IsSemiformula Target 1 (markAt ι (^#0 : V)) := markAt_semiformula ι (by simp)
  have h1 : IsSemiformula Target 1 (tq ι.mark : V) := by simpa using tq_semiformula (V := V) ι.mark
  have hw : IsSemitermVec Target 1 0 (^&0 ∷ (0 : V)) := by
    rw [show (1 : V) = 0 + 1 by simp]; simp
  have hw₁ : IsSemitermVec Target 1 1 (^#0 ∷ (0 : V)) := by
    rw [show (1 : V) = 0 + 1 by simp]; simp
  have e1 : shift Target (markAt ι (^#0 : V)) = markAt ι (^#0 : V) := by
    rw [shift_markAt ι (show IsSemiterm Target 1 (^#0 : V) by simp)]; simp
  have e2 : subst Target (^&0 ∷ (0 : V)) (markAt ι (^#0 : V)) = markAt ι (^&0 : V) := by
    unfold markAt
    rw [substs_substs h1 hw hw₁, show (1 : V) = 0 + 1 by simp,
      termSubstVec_cons (by simp) (by simp)]
    simp
  rw [free, substs1, shift_neg hm, e1, substs_neg hm hw, e2]

omit [OpenTuring.FirstOrder.RelationalLanguage Target V] in
/-- `¬Mark &x` descends to `¬Mark &0`. -/
lemma mark_descend : ∀ x : V, Derivable U (insert (neg Target (markAt ι (^&x))) (0 : V)) →
    Derivable U (insert (neg Target (markAt ι (^&0 : V))) (0 : V)) := by
  have hP : 𝚷ᴬ_[1 + 1]-Predicate (fun x : V => Derivable U (insert (neg Target (markAt ι (^&x))) (0 : V)) →
      Derivable U (insert (neg Target (markAt ι (^&0 : V))) (0 : V))) := by
    have : 𝚺ᴬ_[1 + 1]-Predicate (Derivable (V := V) U) := .of_lt Derivable.definable (by simp)
    have : 𝚷ᴬ_[1 + 1]-Predicate (Derivable (V := V) U) := .of_lt Derivable.definable (by simp)
    definability
  refine InductionOnHierarchy.succ_induction_sigma 𝚷 (1 + 1) hP (fun h => h) ?_
  intro x ih h
  apply ih
  have hm : IsFormula Target (neg Target (markAt ι (^&x))) :=
    IsSemiformula.neg_iff.mpr (markAt_semiformula ι (by simp))
  refine unshift₁ hm ?_
  rw [shift_neg (markAt_semiformula ι (m := 0) (by simp)), shift_markAt ι (m := 0) (show IsSemiterm Target 0 (^&x : V)
    by simp)]
  simpa using h

omit [OpenTuring.FirstOrder.RelationalLanguage Target V] in
/-- With a derivation of `∃e Mark e`, `¬Mark &x` refutes `U`. -/
theorem refute_of_marker_proof {x : V} (hex : Derivable U (insert (^∃ (markAt ι (^#0 : V))) (0 : V)))
    (h : Derivable U (insert (neg Target (markAt ι (^&x))) (0 : V))) :
    Bootstrapping.Provable U (^⊥ : V) := by
  have h₀ := mark_descend ι x h
  have hm1 : IsSemiformula Target 1 (markAt ι (^#0 : V)) := markAt_semiformula ι (by simp)
  have hall : Derivable U (insert (^∀ (neg Target (markAt ι (^#0 : V)))) (0 : V)) :=
    Derivable.all (IsSemiformula.neg_iff.mpr hm1) (by simpa [markAt_free, setShift_zero] using h₀)
  have h₂ : Derivable U (0 : V) :=
    Derivable.cut (^∀ (neg Target (markAt ι (^#0 : V)))) (by simpa using hall)
      (by simpa [hm1.isUFormula] using hex)
  refine (internal_provable_iff_internal_derivable).mpr
    (Derivable.wk (singleton_formulaSet (by simp)) (fun y hy => by simp at hy) h₂)

omit [OpenTuring.FirstOrder.RelationalLanguage Target V] in
/-- With the axiom `∃e Mark e`, `¬Mark &x` refutes `U`. -/
theorem refute_of_mark {x : V} (hM : ^∃ (markAt ι (^#0 : V)) ∈ U.Δ₁Class)
    (h : Derivable U (insert (neg Target (markAt ι (^&x))) (0 : V))) :
    Bootstrapping.Provable U (^⊥ : V) := by
  apply refute_of_marker_proof ι _ h
  exact Derivable.by_axm (singleton_formulaSet (by simpa using markAt_semiformula ι (by simp))) _ (by simp) hM

/-- An internal refutation of `T` gives an internal refutation of `U`. -/
theorem refutation_of_interpretation {U : Theory Target} [U.Δ₁] (T : ArithmeticTheory) [T.Δ₁]
    (hF : InterpFacts ι U) (hT : AxStep ι T U V)
    (hM : ^∃ (markAt ι (^#0 : V)) ∈ U.Δ₁Class) (h : Bootstrapping.Provable T (^⊥ : V)) :
    Bootstrapping.Provable U (^⊥ : V) := by
  obtain ⟨x, hx⟩ := stage_one T hF hT h
  exact refute_of_mark ι hM hx


end

end OpenTuring.Arithmetic.Interpretation
