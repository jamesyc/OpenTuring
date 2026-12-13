module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingLevyReflection
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingReflectedLevels

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Rank (SuccClosed)

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RankStatement
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Pt" => Domain (fun x y : V => x ∈ y)

/-- The preimages of the condition set and order for the full rank
collapse are the smaller rank collapse and its end-extension order. -/
theorem matched_rank_levy (b θ μ δ : Ordinal V) (bc : SuccClosed b) (tc : SuccClosed θ)
    (mb : μ < b) (j : Pt (cumulativeLevel b.val) → Pt (cumulativeLevel θ.val))
    (elem : ∀ {n : Nat} (φ : Formula n) v, φ.eval (domainMem (cumulativeLevel b.val)) v ↔
      φ.eval (domainMem (cumulativeLevel θ.val)) (j ∘ v))
    (γ P R : Pt (cumulativeLevel b.val)) (crit : (j ⟨μ.val,OpenTuring.SetTheory.Rank.ordinal_subset_level b _ mb⟩).val = δ.val)
    (width : (j γ).val = γ.val) (poset : (j P).val = levy γ.val (cumulativeLevel δ.val))
    (order : (j R).val = extensionOrder (j P).val) :
    P.val = levy γ.val (cumulativeLevel μ.val) ∧ R.val = extensionOrder P.val := by
  let X : Pt (cumulativeLevel b.val) := ⟨cumulativeLevel μ.val,OpenTuring.SetTheory.Rank.level_in_level b mb⟩
  have coordinates : (j X).val = cumulativeLevel δ.val := (rank_map_level b θ bc j elem μ mb).trans (congrArg cumulativeLevel crit)
  refine ⟨reflected_levy_conditions b θ bc tc j elem P γ X ?_,
    (reflected_extension_order (OpenTuring.SetTheory.Rank.level_transitive b) (OpenTuring.SetTheory.Rank.level_transitive θ) j elem P R).mpr order⟩
  rw [width,coordinates]
  exact poset

end OpenTuring.SetTheory.Forcing.RankForcing
