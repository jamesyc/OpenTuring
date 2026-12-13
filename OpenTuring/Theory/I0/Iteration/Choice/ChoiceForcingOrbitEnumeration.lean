module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingCriticalEnumeration

public section

open OpenTuring.SetTheory.Classes (base_in_class class_mem)

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevelDef cumulativeLevel_defines cumulativeLevel_mono)
open OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun x y : V => x ∈ y)

@[expose] def RankEnumerates (k : V) : Prop :=
  ∀ Y ∈ cumulativeLevel k, IsNonempty Y → ∃ α ∈ k, ∃ f ∈ Y ^ α, range f = Y

private def rankEnumeratesDef : SetTheorySemisentence 1 :=
  “k. ∀ S, !cumulativeLevelDef S k → ∀ Y ∈ S, !isNonempty Y →
    ∃ α ∈ k, ∃ f, !OpenTuring.SetTheory.Graphs.functionGraph f Y α ∧ !range.dfn Y f”

private theorem rankEnumerates_defines : ℒₛₑₜ-predicate[V] RankEnumerates via rankEnumeratesDef :=
  .mk fun v => by simp [rankEnumeratesDef,RankEnumerates,cumulativeLevel_defines.iff,isNonempty,isNonempty_def,
    Rew.q_subst,OpenTuring.SetTheory.Graphs.functionGraph_defines.iff,range.defined.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,eq_comm]

private theorem class_rank_enumerates {γ : Ordinal V} (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    {X : V} (carrier : X = cumulativeLevel (γ.succ : V)) [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (κ : Ordinal V) (below : κ < γ) :
    let k : ConstructiblePoint X := ⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X κ⟩
    RankEnumerates k ↔ RankEnumerates (κ : V) := by
  let k : ConstructiblePoint X := ⟨κ,OpenTuring.SetTheory.Classes.ordinal_in_class X κ⟩
  have actual : (cumulativeLevel k).val = cumulativeLevel (κ : V) :=
    TransitiveClass.cumulativeLevel_val γ.succ (by rw [← carrier]; exact base_in_class X) (OpenTuring.SetTheory.Classes.ordinal_in_class X) κ
      (le_of_lt (below.trans γ.lt_succ))
  have large := cumulativeLevel_mono (le_of_lt below)
  constructor
  · intro all Y hy populated
    let y : ConstructiblePoint X := ⟨Y,class_mem (cumulativeLevel k).property (actual.symm ▸ hy)⟩
    obtain ⟨a,ha⟩ := populated.nonempty
    have nonempty : IsNonempty y := ⟨⟨a,class_mem y.property ha⟩,ha⟩
    have inside : y ∈ cumulativeLevel k := (show Y ∈ (cumulativeLevel k).val from actual.symm ▸ hy)
    obtain ⟨n,hn,f,fn,onto⟩ := all y inside nonempty
    exact ⟨n.val,hn,f.val,(class_function_iff f n y).mp fn,(class_range_val f).symm.trans (congrArg Subtype.val onto)⟩
  · intro all y hy populated
    obtain ⟨a,ha⟩ := populated.nonempty
    have low : y.val ∈ cumulativeLevel (κ : V) := actual ▸ (show y.val ∈ (cumulativeLevel k).val from hy)
    obtain ⟨n,hn,f,fn,onto⟩ := all y.val low ⟨a.val,ha⟩
    let t : ConstructiblePoint X := ⟨n,class_mem k.property hn⟩
    have input : n ⊆ cumulativeLevel (γ : V) := fun i hi => OpenTuring.SetTheory.Rank.ordinal_subset_level γ _ (γ.ordinal.toIsTransitive.transitive _ below i
      (κ.ordinal.toIsTransitive.transitive _ hn i hi))
    have nested := (OpenTuring.SetTheory.Rank.level_transitive κ).transitive y.val low
    have inX : f ∈ X := carrier.symm ▸ graph_in_carrier γ closed input (subset_trans nested large) fn
    let g : ConstructiblePoint X := ⟨f,class_mem (base_in_class X) inX⟩
    exact ⟨t,hn,g,(class_function_iff g t y).mpr fn,Subtype.ext ((class_range_val g).trans onto)⟩

/-- The short enumerations below the critical point propagate to every
stage of its critical orbit, with membership in the constructible class
checked using the rank bound on each individual graph. -/
theorem enumerate_along_critical_orbit (γ κ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ) (before : κ < γ)
    {X code s : V} (carrier : X = cumulativeLevel (γ.succ : V))
    (coded : OpenTuring.SetTheory.Coding.SetAssignments.CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (fixed : ∀ i ∈ (κ : V), At E code i i) (orbit : CriticalOrbit (γ : V) (κ : V) code s)
    [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {j : ConstructiblePoint X → ConstructiblePoint X}
    (elementary : Elementary (· ∈ ·) j)
    (agrees : ∀ x : ConstructiblePoint X, x.val ∈ X → ∀ y, At E code x.val y ↔ y = (j x).val)
    (dc : OrdinalChoice.HistoryChoice (κ : V)) :
    ∀ n ∈ (ω : V), RankEnumerates (znth s n) := by
  have seq : Seq s := ⟨IsFunction.of_mem orbit.indexed,ω,domain_eq_of_mem_function orbit.indexed,inferInstance⟩
  have len := seq.lh_eq_of (domain_eq_of_mem_function orbit.indexed)
  have inside (n : V) (hn : n ∈ (ω : V)) : znth s n ∈ (γ : V) :=
    (mem_of_mem_functions orbit.indexed (seq.znth (len.symm ▸ hn))).2
  have desc := (rankEnumerates_defines (V := V)).to_definable
  apply naturalNumber_induction (fun n => RankEnumerates (znth s n)) (by definability)
  · rw [orbit.starts]
    intro Y hy pop
    obtain ⟨α,hα,f,fn,onto⟩ := enumerate_below_critical γ κ closed before carrier coded fixed orbit elementary agrees dc hy pop
    exact ⟨α,hα,f,fn,onto⟩
  · intro n hn ih
    let k := (γ.ordinal.of_mem (inside n hn)).toOrdinal
    let t := (γ.ordinal.of_mem (inside _ (ω_succ_closed hn))).toOrdinal
    let a : ConstructiblePoint X := ⟨k,OpenTuring.SetTheory.Classes.ordinal_in_class X k⟩
    let b : ConstructiblePoint X := ⟨t,OpenTuring.SetTheory.Classes.ordinal_in_class X t⟩
    have hx : a.val ∈ X := by
      change znth s n ∈ X
      rw [carrier]
      exact cumulativeLevel_mono (le_of_lt γ.lt_succ) _ (OpenTuring.SetTheory.Rank.ordinal_subset_level γ _ (inside n hn))
    have transported : j a = b := Subtype.ext ((agrees a hx b.val).mp (orbit.follows n hn)).symm
    have inClass : RankEnumerates a := (class_rank_enumerates closed carrier k (inside n hn)).mpr ih
    have mapped : RankEnumerates (j a) := (SetTheoryMap.relation elementary rankEnumerates_defines ![a]).mp inClass
    rw [transported] at mapped
    exact (class_rank_enumerates closed carrier t (inside _ (ω_succ_closed hn))).mp mapped

end OpenTuring.Theory.I0.Iteration
