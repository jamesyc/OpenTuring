module
public import OpenTuring.Theory.I0.Iteration.Limit.DiagonalEmbedding
public import OpenTuring.Theory.I0.Iteration.Limit.LimitCarrierGraph

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (each : ∀ i ∈ (ω : V), IterationState height W X (znth history i) ∧ Advances X (znth history i) (znth history (SetTheory.succ i)))
include w closed clock pairs onto each

/-- The class and its diagonal action have definitions over L(X)
using the lower graph at any chosen time. -/
theorem Witness.diagonal_definitions_at_time {t : V} (ht : t ∈ (ω : V)) :
    letI := class_zf X
    let Point := ConstructiblePoint X
    let seed : Point := ⟨_,((each t ht).1.2.choose_spec).proper⟩
    (∀ x : Point, InnerLimitModel (basePoint X) seed x ↔ AmbientCollapsed X history x.val) ∧
    ∀ x y : Point, InnerDiagonal (basePoint X) seed x y ↔ DiagonalAt X history x.val y.val := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let j := (each t ht).1.2.choose_spec
  have jClosed : OpenTuring.SetTheory.Rank.SuccClosed j.heightOrdinal.toOrdinal :=
    (show w.heightOrdinal.toOrdinal = j.heightOrdinal.toOrdinal from Ordinal.ext rfl) ▸ closed
  let tail := finiteTail history t
  let steps := finiteTail_steps ht each
  have start : znth tail 0 = (⟨kpair.π₁ (znth history t),kpair.π₂ (znth history t)⟩ₖ : V) := by
    rw [finiteTail_at _ _ zero_mem_ω,OpenTuring.OmegaInterpretation.add_zero]
    exact (each t ht).1.1
  constructor
  · intro x
    have model := j.inner_limit_model_iff jClosed clock pairs onto steps start x.val
    rw [w.finite_tail_collapsed closed clock pairs onto each ht] at model
    exact ⟨fun h => model.mpr ⟨x,rfl,h⟩,fun h => by
      obtain ⟨z,same,member⟩ := model.mp h
      exact (show z = x from Subtype.ext same) ▸ member⟩
  · intro x y
    exact (j.inner_diagonal_iff jClosed clock pairs onto start steps x y).trans
      (w.diagonal_independent_of_tail closed clock pairs onto each ht x.val y.val)

end OpenTuring.Theory.I0.Iteration
