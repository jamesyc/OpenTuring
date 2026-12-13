module
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Iteration

/-! Structural proof operations for Craig padding, for any effective first-order language. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Padding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma insert_formulaSet {p s : V} (hp : IsFormula L p) (hs : IsFormulaSet L s) :
    IsFormulaSet L (insert p s) := by
  intro y hy
  rcases mem_bitInsert_iff.mp hy with rfl | hy
  · exact hp
  · exact hs y hy

variable {U : Theory L} [U.Δ₁]

/-- A padded axiom `θ ⋏ v` gives `θ` in any context. -/
lemma derivable_of_padded {θ v s : V} (hθ : IsFormula L θ) (hv : IsFormula L v)
    (hs : IsFormulaSet L s) (hax : θ ^⋏ v ∈ U.Δ₁Class) : Derivable U (insert θ s) := by
  have hθs := insert_formulaSet hθ hs
  have hand : IsFormula L (θ ^⋏ v) := by simp [hθ, hv]
  have d₁ : Derivable U (insert (θ ^⋏ v) (insert θ s)) :=
    Derivable.by_axm (insert_formulaSet hand hθs) _ (by simp) hax
  have hnθ : IsFormula L (neg L θ) := IsSemiformula.neg_iff.mpr hθ
  have hnv : IsFormula L (neg L v) := IsSemiformula.neg_iff.mpr hv
  have hneg : neg L (θ ^⋏ v) = neg L θ ^⋎ neg L v := by
    simp [hθ.isUFormula, hv.isUFormula]
  have d₂ : Derivable U (insert (neg L (θ ^⋏ v)) (insert θ s)) := by
    rw [hneg]
    have hS : IsFormulaSet L (insert (neg L θ ^⋎ neg L v) (insert θ s)) :=
      insert_formulaSet (by simp [hnθ, hnv]) hθs
    refine Derivable.or_m (p := neg L θ) (q := neg L v) (by simp) ?_
    exact Derivable.em (insert_formulaSet hnθ (insert_formulaSet hnv hS)) θ (by simp) (by simp)
  exact Derivable.cut (θ ^⋏ v) d₁ d₂

/-- `⊤ⁿ` is derivable in any context. -/
lemma derivable_verums {s : V} (hs : IsFormulaSet L s) :
    ∀ n : V, Derivable U (insert (qqVerums n) s) := by
  intro n
  induction n using ISigma1.sigma1_succ_induction
  · definability
  · simpa using Derivable.verum (T := U) (insert_formulaSet (by simp) hs) (by simp)
  · rename_i n ih
    rw [qqVerums_succ]
    have hv : IsFormula L (qqVerums n : V) := IsSemiformula.qqVerums n
    have hS := insert_formulaSet (show IsFormula L (^⊤ ^⋏ qqVerums n : V) by simp) hs
    refine Derivable.and_m (p := ^⊤) (q := qqVerums n) (by simp) ?_ ?_
    · exact Derivable.verum (insert_formulaSet (by simp) hS) (by simp)
    · refine Derivable.wk (insert_formulaSet hv hS) ?_ ih
      intro y hy
      rcases mem_bitInsert_iff.mp hy with rfl | hy
      · simp
      · simp [hy]

lemma shift_verums : ∀ n : V, shift L (qqVerums n) = qqVerums n := by
  intro n
  induction n using ISigma1.sigma1_succ_induction
  · definability
  · simp
  · rename_i n ih
    rw [qqVerums_succ, shift_and (by simp) (IsSemiformula.qqVerums (n := 0) n).isUFormula,
      shift_verum, ih]

end OpenTuring.Arithmetic.Padding
