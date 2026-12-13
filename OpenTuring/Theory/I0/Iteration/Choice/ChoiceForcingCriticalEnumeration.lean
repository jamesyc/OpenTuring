module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingCritical
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingEnumeration

public section

open OpenTuring.SetTheory.Classes (base_in_class class_mem)

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_mono)
open OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun x y : V => x ∈ y)

/-- A graph on a set of lower-rank indices with lower-rank values lies in
the carrier. This applies to arbitrary ordinal enumerations and injections. -/
theorem graph_in_carrier (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    {A B f : V} (dom : A ⊆ cumulativeLevel (γ : V)) (cod : B ⊆ cumulativeLevel (γ : V))
    (fn : f ∈ B ^ A) : f ∈ cumulativeLevel (γ.succ : V) := by
  rw [OpenTuring.SetTheory.Rank.level_succ,mem_power_iff]
  intro p hp
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn p hp)
  exact pair_at_limit γ closed (dom a ha) (cod b hb)

/-- Every nonempty set below the critical rank has a short ordinal
enumeration in the ambient model of history-dependent choice. -/
theorem enumerate_below_critical (γ κ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ) (before : κ < γ)
    {X code s : V} (carrier : X = cumulativeLevel (γ.succ : V))
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (fixed : ∀ i ∈ (κ : V), At E code i i) (orbit : CriticalOrbit (γ : V) (κ : V) code s)
    [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {j : ConstructiblePoint X → ConstructiblePoint X}
    (elementary : Elementary (· ∈ ·) j)
    (agrees : ∀ x : ConstructiblePoint X, x.val ∈ X → ∀ y, At E code x.val y ↔ y = (j x).val)
    (dc : OrdinalChoice.HistoryChoice (κ : V)) {Y : V} (inK : Y ∈ cumulativeLevel (κ : V)) (pop : IsNonempty Y) :
    ∃ α : Ordinal V, α < κ ∧ ∃ f ∈ Y ^ (α : V), range f = Y := by
  let W := cumulativeLevel (γ : V)
  have smaller : cumulativeLevel (κ : V) ⊆ W := cumulativeLevel_mono (le_of_lt before)
  have wider : W ⊆ X := carrier.symm ▸ cumulativeLevel_mono (le_of_lt γ.lt_succ)
  let point (x : V) (hx : x ∈ X) : ConstructiblePoint X := ⟨x,class_mem (base_in_class X) hx⟩
  have kIn := wider _ (OpenTuring.SetTheory.Rank.ordinal_subset_level γ _ before)
  let K := point (κ : V) kIn
  let S := point Y (wider _ (smaller Y inK))
  have fixedAll := rank_graph_fixes_below γ closed coded κ (le_of_lt before) fixed
  have fixes (x : ConstructiblePoint X) (hx : x.val ∈ cumulativeLevel (κ : V)) : j x = x :=
    Subtype.ext ((agrees x (wider _ (smaller _ hx)) _).mp (fixedAll _ hx)).symm
  have atNext := orbit.follows 0 zero_mem_ω
  have moves := orbit.increasing 0 zero_mem_ω
  rw [orbit.starts] at moves atNext
  have rise : K ∈ j K := by
    change (κ : V) ∈ (j K).val
    rw [← (agrees K kIn _).mp atNext]
    exact moves
  have lowerOrd : (κ : V) ⊆ W := fun i hi => OpenTuring.SetTheory.Rank.ordinal_subset_level γ i (γ.ordinal.toIsTransitive.transitive _ before i hi)
  have lowerY : Y ⊆ W := fun y hy => smaller y ((OpenTuring.SetTheory.Rank.level_transitive κ).transitive _ inK y hy)
  apply OrdinalChoice.enumerate_before_of_no_injection κ pop (dc Y)
  rintro ⟨f,fn,inj⟩
  have fIn : f ∈ X := carrier.symm ▸ graph_in_carrier γ closed lowerOrd lowerY fn
  let g := point f fIn
  apply OrdinalChoice.no_injection_into_pointwise_fixed elementary (κ := K) (Y := S) rise _
    (fixes S inK) (fun y hy => fixes y ((OpenTuring.SetTheory.Rank.level_transitive κ).transitive Y inK _ hy))
  · refine ⟨g,(class_function_iff g K S).mpr fn,fun x y z first second => ?_⟩
    exact Subtype.ext (inj x.val y.val z.val ((class_entry_iff g x z).mp first) ((class_entry_iff g y z).mp second))
  · intro i hi
    exact Subtype.ext ((agrees i (wider _ (lowerOrd _ hi)) _).mp (fixed _ hi)).symm

end OpenTuring.Theory.I0.Iteration
