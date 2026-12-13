module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingCriticalRegular

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open InverseReflection (edgeDef pairDef pair_defines edge_defines pair_bounded edge_bounded ball_bound bex_bound imp_bound)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def orderShape : SetTheorySemisentence 2 :=
  “R P. (∀ z ∈ R, ∃ p ∈ P, ∃ q ∈ P, !pairDef z p q ∧ (∀ u ∈ q, u ∈ p)) ∧
    ∀ p ∈ P, ∀ q ∈ P, (∀ u ∈ q, u ∈ p) → !edgeDef R p q”

private theorem orderShape_bounded : ℬ[∈, ℒₛₑₜ].Closure orderShape := by
  have edge := edge_bounded
  have pair := pair_bounded
  unfold orderShape
  repeat' first | (solve | apply Bounding.Closure.rew; assumption) | apply bex_bound | apply ball_bound |
    apply imp_bound | apply Bounding.Closure.and | exact Bounding.Closure.rel _ _

private theorem orderShape_eval (v : Fin 2 → V) : orderShape.Evalb v ↔ v 0 = extensionOrder (v 1) := by
  have raw : orderShape.Evalb v ↔
      (∀ z ∈ v 0, ∃ p ∈ v 1, ∃ q ∈ v 1, z = (⟨p,q⟩ₖ : V) ∧ q ⊆ p) ∧
        ∀ p ∈ v 1, ∀ q ∈ v 1, q ⊆ p → (⟨p,q⟩ₖ : V) ∈ v 0 := by
    simp [orderShape,edge_defines.iff,pair_defines.iff,subset_def,Matrix.comp_vecCons',Matrix.vec_single_eq_const,Function.comp_def]
  have shape {z : V} (hz : z ∈ extensionOrder (v 1)) : ∃ p ∈ v 1, ∃ q ∈ v 1, z = (⟨p,q⟩ₖ : V) ∧ q ⊆ p := by
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_prod_iff.mp (extensionOrder_subset _ _ hz)
    exact ⟨p,hp,q,hq,rfl,(extensionOrder_iff.mp hz).2.2⟩
  rw [raw]
  constructor
  · rintro ⟨only,all⟩
    apply mem_ext_iff.mpr
    intro z
    constructor
    · intro hz
      obtain ⟨p,hp,q,hq,rfl,sub⟩ := only z hz
      exact extensionOrder_iff.mpr ⟨hp,hq,sub⟩
    · intro hz
      obtain ⟨p,hp,q,hq,rfl,sub⟩ := shape hz
      exact all p hp q hq sub
  · intro eq
    exact ⟨fun _ hz => shape (eq ▸ hz),fun _ hp _ hq sub => eq.symm ▸ extensionOrder_iff.mpr ⟨hp,hq,sub⟩⟩

/-- End-extension orders are absolute at arbitrary transitive stages.
In particular the preimage of the target order is exactly the
end-extension order on the reflected conditions. -/
theorem reflected_extension_order {B T : V} (bt : IsTransitive B) (tt : IsTransitive T)
    (j : Domain (fun x y : V => x ∈ y) B → Domain (fun x y : V => x ∈ y) T)
    (elem : ∀ {n : Nat} (φ : Formula n) v, φ.eval (domainMem B) v ↔ φ.eval (domainMem T) (j ∘ v))
    (P R : Domain (fun x y : V => x ∈ y) B) :
    R.val = extensionOrder P.val ↔ (j R).val = extensionOrder (j P).val := by
  exact (orderShape_eval _).symm.trans ((elementarity_bounded bt tt j elem orderShape orderShape_bounded ![R,P]).trans (orderShape_eval _))

end OpenTuring.SetTheory.Forcing.RankForcing
