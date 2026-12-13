module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingGround
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingInternalCutoff
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingLocalBranch

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Rank (SuccClosed)

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono cumulativeLevel_covers)
open OpenTuring.SetTheory.RankStatement OpenTuring.SetTheory.OrdinalChoice OpenTuring.SetTheory.RelativeHierarchy
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Full γ-DC in the collapse of a rank-reflecting δ. Both the rule and
its state space range over the entire new model. -/
theorem levy_forces_history_choice (γ δ : Ordinal V) (below : γ < δ) (reflects : ReflectsAllRanks δ.val)
    (closed : SuccClosed γ) (reg : RegularLength γ.val) (naturals : (ω : V) ⊆ γ.val)
    (short : ∀ β : Ordinal V, β < γ → HistoryChoice β.val) :
    let P := levy γ.val (cumulativeLevel δ.val)
    ∀ G : GroundGeneric P (Refines (extensionOrder P)),
      let tr := extensionOrder_trans P
      let re := extensionOrder_refl P
      let top : (∅ : V) ∈ P := levy_empty (naturals _ zero_mem_ω)
      let greatest : ∀ p ∈ P, Refines (extensionOrder P) p ∅ := fun p hp => extensionOrder_iff.mpr ⟨hp,top,empty_subset p⟩
      letI := generic_extension_zf tr G re top greatest
      HistoryChoice (check tr G re ∅ γ.val) := by
  let P := levy γ.val (cumulativeLevel δ.val)
  dsimp only
  intro G
  have top : (∅ : V) ∈ P := levy_empty (naturals _ zero_mem_ω)
  have greatest (p : V) (hp : p ∈ P) : Refines (extensionOrder P) p ∅ := extensionOrder_iff.mpr ⟨hp,top,empty_subset p⟩
  letI := generic_extension_zf (extensionOrder_trans P) G (extensionOrder_refl P) top greatest
  let N := genericNameModel (extensionOrder_trans P) G (extensionOrder_refl P)
  intro Y R pop serial
  obtain ⟨a,rfl⟩ := N.onto Y
  obtain ⟨r,rfl⟩ := N.onto R
  obtain ⟨α,ha⟩ := cumulativeLevel_covers a
  obtain ⟨β,hb⟩ := cumulativeLevel_covers r
  obtain ⟨π,hp⟩ := cumulativeLevel_covers P
  obtain ⟨ρ,ho⟩ := cumulativeLevel_covers (extensionOrder P)
  obtain ⟨τ,above,tc⟩ := limit_above (max (max α β) (max π δ))
  have bounds : α < τ ∧ β < τ ∧ π < τ ∧ δ < τ := by simpa only [max_lt_iff,and_assoc] using above
  obtain ⟨at₀,bt,pt,dt⟩ := bounds
  obtain ⟨θ,upper,hc⟩ := limit_above (max ρ τ)
  obtain ⟨ot,th⟩ := max_lt_iff.mp upper
  have pin := cumulativeLevel_mono pt.le _ hp
  let D : Stage V := ⟨θ,hc,⟨cumulativeLevel τ.val,OpenTuring.SetTheory.Rank.level_in_level θ th⟩,⟨P,cumulativeLevel_mono th.le _ pin⟩,
    ⟨extensionOrder P,cumulativeLevel_mono ot.le _ ho⟩,OpenTuring.SetTheory.Rank.level_transitive τ,extensionOrder_trans P,G,extensionOrder_refl P⟩
  exact local_levy_branch D γ δ τ rfl rfl rfl (lt_trans below dt) tc th pin
    (reflects _ below _ θ.ordinal (lt_trans dt th)) closed reg naturals short top greatest
    ⟨a,cumulativeLevel_mono at₀.le _ ha⟩ ⟨r,cumulativeLevel_mono bt.le _ hb⟩ pop serial

end OpenTuring.SetTheory.Forcing.RankForcing
