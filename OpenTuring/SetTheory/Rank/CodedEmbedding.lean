module
public import OpenTuring.SetTheory.Coding.DecodedElementarity
public import OpenTuring.SetTheory.Coding.CodedRestrictions
public import OpenTuring.SetTheory.Rank.FoundationCollection
public import OpenTuring.SetTheory.Coding.FoundationOperations
public import OpenTuring.SetTheory.Choice.CodedClosedChoice
public import OpenTuring.SetTheory.Rank.SuccessorClosure
public import OpenTuring.SetTheory.Classes.Coded.SetOperations
public import Foundation.FirstOrder.SetTheory.BST.BST
public import Foundation.FirstOrder.SetTheory.Basic.Model
public import OpenTuring.SetTheory.Coding.ElementarySets
public import OpenTuring.SetTheory.Coding.FiniteFormulaEncoding
public import OpenTuring.FirstOrder.MembershipElementarity
public import OpenTuring.SetTheory.Rank.CodedFiniteTraces
public import OpenTuring.SetTheory.Rank.CodedElementarity
public import OpenTuring.SetTheory.Rank.CodedFiniteFixes
public import OpenTuring.SetTheory.Rank.CodedLevels
public import OpenTuring.SetTheory.Rank.CodedNaturals
public import OpenTuring.SetTheory.Rank.CodedStage
public import OpenTuring.SetTheory.Rank.CodedWitness
public import Init.Core
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder

@[expose] public section

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Rank (SuccClosed succ_or_closed)

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.RankStatement
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode OpenTuring.SetTheory.Coding.SetAssignments
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevelDef cumulativeLevel_defines mem_cumulativeLevel cumulativeLevel_mono)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)
local notation "Point" => Domain E

open OpenTuring.SetTheory.RelativeSetOperations (union_power)

private theorem moves_below_power {D j : V} (transitive : IsTransitive D) {f : Map D} (code : Encodes E D j f)
    (elementary : OpenTuring.FirstOrder.MembershipFragment.Elementary (domainMem D) f) {R : V} (shape : D = ℘ R)
    (moved : ∃ p ∈ D, ¬At E j p p) : ∃ x : Point D, x.val ∈ R ∧ f x ≠ x := by
  classical
  by_contra none
  obtain ⟨p, hp, moved⟩ := moved
  let pt : Point D := ⟨p, hp⟩
  have fixed (x : Point D) (inside : x.val ∈ R) : f x = x := by
    by_contra changes
    exact none ⟨x, inside, changes⟩
  apply moved
  apply (code.at_iff pt p).mpr
  apply mem_ext_iff.mpr
  intro x
  have reflects (inside : x ∈ R) : x ∈ p ↔ x ∈ (f pt).val := by
    have RIn : R ∈ D := shape.symm ▸ self_mem_power R
    let point : Point D := ⟨x, transitive.transitive _ RIn x inside⟩
    have preservation := elementary.mem_iff point pt
    rw [fixed point inside] at preservation
    exact preservation
  exact ⟨fun hx => (reflects ((mem_power_iff.mp (shape ▸ (f pt).property)) x hx)).mpr hx,
    fun hx => (reflects ((mem_power_iff.mp (shape ▸ hp)) x hx)).mp hx⟩

private theorem complement_at_limit (γ : Ordinal V) (closed : SuccClosed γ)
    {x : V} (inside : x ∈ cumulativeLevel (γ : V)) :
    cumulativeLevel (γ : V) \ {x} ∉ cumulativeLevel (γ : V) := by
  intro complement
  obtain ⟨a, aBelow, atA⟩ := (mem_cumulativeLevel γ).mp inside
  obtain ⟨b, bBelow, atB⟩ := (mem_cumulativeLevel γ).mp complement
  let α : Ordinal V := (IsOrdinal.of_mem aBelow).toOrdinal
  let β : Ordinal V := (IsOrdinal.of_mem bBelow).toOrdinal
  let high := max α β
  have below : high < γ := max_lt_iff.mpr ⟨aBelow, bBelow⟩
  have xIn : x ∈ cumulativeLevel (high.succ : V) := by
    rw [OpenTuring.SetTheory.Rank.level_succ, mem_power_iff]
    exact subset_trans atA (cumulativeLevel_mono (le_max_left α β))
  have covers : cumulativeLevel (γ : V) ⊆ cumulativeLevel (high.succ : V) := by
    intro w hw
    by_cases same : w = x
    · exact same.symm ▸ xIn
    · have present : w ∈ cumulativeLevel (γ : V) \ {x} := mem_sdiff_iff.mpr
        ⟨hw, fun h => same (mem_singleton_iff.mp h)⟩
      exact cumulativeLevel_mono (le_trans (le_max_right α β) (le_of_lt high.lt_succ)) _ (atB w present)
  have marker := OpenTuring.SetTheory.Rank.level_in_level γ (β := (high.succ : V)) (closed high below)
  exact mem_irrefl _ (covers _ marker)

private theorem filled_of_elementary (γ : Ordinal V) {j : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) j)
    (moves : ∃ x ∈ cumulativeLevel (γ.succ.succ : V), ¬At E j x x)
    {U : V} (atU : j ∈ U) : RankStage.Filled (cumulativeLevel (γ.succ.succ : V)) j U := by
  classical
  let D := cumulativeLevel (γ.succ.succ : V)
  let R := cumulativeLevel (γ.succ : V)
  let W := cumulativeLevel (γ : V)
  have DPower : D = ℘ R := OpenTuring.SetTheory.Rank.level_succ γ.succ
  have RPower : R = ℘ W := OpenTuring.SetTheory.Rank.level_succ γ
  have transitive : IsTransitive D := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  obtain ⟨f, code, elementary⟩ := coded.decoded_elementary
  let Rpoint : Point D := ⟨R, DPower.symm ▸ self_mem_power R⟩
  have Rfixed : f Rpoint = Rpoint := largest_fixed transitive elementary Rpoint fun x hx =>
    mem_power_iff.mp (DPower ▸ hx)
  have wIn : W ∈ R := by rw [RPower]; exact self_mem_power W
  let Wpoint : Point D := ⟨W, transitive.transitive R Rpoint.property W wIn⟩
  have WUnion : W = ⋃ˢ R := by rw [RPower, union_power]
  have Wfixed : f Wpoint = Wpoint := by
    apply Subtype.ext
    have result := RelativeSetOperations.preserves_union transitive elementary (out := Wpoint) (A := Rpoint) WUnion
    rw [Rfixed] at result
    exact result.trans WUnion.symm
  obtain ⟨x, xR, xMoves⟩ := moves_below_power transitive code elementary DPower moves
  have liftMoved : ∃ y : Point D, y.val ∈ R ∧ y.val ∉ W ∧ f y ≠ y := by
    by_cases xBelow : x.val ∈ W
    · let deleted : V := W \ {x.val}
      have sub : deleted ⊆ W := fun z hz => (mem_sdiff_iff.mp hz).1
      have deletedR : deleted ∈ R := RPower.symm ▸ mem_power_iff.mpr sub
      let y : Point D := ⟨deleted, transitive.transitive _ Rpoint.property _ deletedR⟩
      have outside : deleted ∉ W := by
        rcases succ_or_closed γ with ⟨η, top⟩ | closed
        · let F := cumulativeLevel (η : V)
          have power : W = ℘ F := by simpa only [W, top] using OpenTuring.SetTheory.Rank.level_succ η
          have FIn : F ∈ W := power.symm ▸ self_mem_power F
          let marker : Point D := ⟨F, transitive.transitive _ Wpoint.property _ FIn⟩
          have markerUnion : F = ⋃ˢ W := by rw [power, union_power]
          have markerFixed : f marker = marker := by
            apply Subtype.ext
            have result := RelativeSetOperations.preserves_union transitive elementary (out := marker) (A := Wpoint) markerUnion
            rw [Wfixed] at result
            exact result.trans markerUnion.symm
          have distinct : F ≠ x.val := fun same => xMoves ((Subtype.ext same : marker = x) ▸ markerFixed)
          have included : F ∈ deleted := mem_sdiff_iff.mpr ⟨FIn,
            fun hi => distinct (mem_singleton_iff.mp hi)⟩
          intro contradiction
          exact mem_irrefl F ((mem_power_iff.mp (power ▸ contradiction)) F included)
        · exact complement_at_limit γ closed xBelow
      refine ⟨y, deletedR, outside, fun fixed => ?_⟩
      have relative := RelativeSetOperations.preserves_delete transitive elementary (out := y) (A := Wpoint) (x := x) rfl
      rw [Wfixed, fixed] at relative
      have member : (f x).val ∈ W := by
        have edge := (elementary.mem_iff x Wpoint).mp xBelow
        simpa only [Wfixed] using edge
      have equal : (f x).val = x.val := by
        by_contra differs
        have inside : (f x).val ∈ deleted := mem_sdiff_iff.mpr ⟨member, fun he => differs (mem_singleton_iff.mp he)⟩
        change deleted = W \ {(f x).val} at relative
        rw [relative] at inside
        have impossible := mem_sdiff_iff.mp inside
        exact impossible.2 (mem_singleton_iff.mpr rfl)
      exact xMoves (Subtype.ext equal)
    · exact ⟨x, xR, xBelow, xMoves⟩
  obtain ⟨y, yR, outside, yMoves⟩ := liftMoved
  have subR : W ⊆ R := cumulativeLevel_mono (le_of_lt γ.lt_succ)
  have contains : insert y.val W ⊆ R := by
    intro z hz
    rcases mem_insert.mp hz with rfl | member
    · exact yR
    · exact subR z member
  have parentIn : insert y.val W ∈ D :=
    (congrArg (fun S : V => insert y.val W ∈ S) DPower).mpr (mem_power_iff.mpr contains)
  let parent : Point D := ⟨insert y.val W, parentIn⟩
  refine ⟨⟨parent.val, parent.property, ?_, ?_⟩, atU⟩
  · intro loop
    have fixed : f parent = parent := Subtype.ext ((code.at_iff parent _).mp loop)
    have preserved := RelativeSetOperations.preserves_insert transitive elementary (out := parent) (A := Wpoint) (x := y) rfl
    rw [fixed, Wfixed] at preserved
    have image : (f y).val ∈ parent.val := preserved.symm ▸ mem_insert.mpr (.inl rfl)
    have staysOut : (f y).val ∉ W := by
      intro inside
      apply outside
      apply (elementary.mem_iff y Wpoint).mpr
      simpa only [Wfixed] using inside
    exact yMoves (Subtype.ext ((mem_insert.mp image).resolve_right staysOut))
  · intro a hA b hB z hz
    change a ∈ D at hA
    rw [DPower, mem_power_iff] at hA
    have inR := hA b hB
    rw [RPower, mem_power_iff] at inR
    exact mem_insert.mpr (.inr (inR z hz))

def rankEmbeddingSentence : SetTheorySentence :=
  “∃ γ D j, !IsOrdinal.dfn γ ∧ (∃ a b, !succ.dfn a γ ∧ !succ.dfn b a ∧ !cumulativeLevelDef D b) ∧
    !codedElementaryDef D j ∧ ∃ p ∈ D, ¬!ClosedChoice.edgeFormula j p p”

theorem models_iff_embedding : V↓[ℒₛₑₜ] ⊧ rankEmbeddingSentence ↔
    ∃ (γ : Ordinal V) (j : V), CodedElementary (cumulativeLevel (γ.succ.succ : V)) j ∧
      ∃ p ∈ cumulativeLevel (γ.succ.succ : V), ¬At E j p p := by
  have reading : V↓[ℒₛₑₜ] ⊧ rankEmbeddingSentence ↔ ∃ γ D j : V,
      IsOrdinal γ ∧ D = cumulativeLevel (SetTheory.succ (SetTheory.succ γ)) ∧ CodedElementary D j ∧
        ∃ p ∈ D, ¬At E j p p := by
    simp [rankEmbeddingSentence, models_iff, IsOrdinal.defined.iff, cumulativeLevel_defines.iff,
      succ.defined.iff, codedElementary_defines.iff, ClosedChoice.eval_edge, at_iff_mem_kpair]
  rw [reading]
  constructor
  · rintro ⟨γ, D, j, ordinal, rfl, coded, moved⟩
    exact ⟨ordinal.toOrdinal, j, coded, moved⟩
  · rintro ⟨γ, j, coded, moved⟩
    exact ⟨γ.val, _, j, γ.ordinal, rfl, coded, moved⟩

theorem witness_of_coded (γ : Ordinal V) {j : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) j)
    (moved : ∃ p ∈ cumulativeLevel (γ.succ.succ : V), ¬At E j p p) :
    ∃ U C, Witness (cumulativeLevel (γ.succ.succ : V)) j U C := by
  obtain ⟨U, C, member, truth, comparison⟩ := truth_family_of_coded coded
  exact ⟨U, C, RankStage.level_has_stages γ.succ.succ, truth, comparison,
    filled_of_elementary γ coded moved member⟩

theorem embedding_height_infinite (γ : Ordinal V) {j : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) j)
    (moved : ∃ p ∈ cumulativeLevel (γ.succ.succ : V), ¬At E j p p) : Ordinal.ω (V := V) ≤ γ := by
  obtain ⟨_, _, witness⟩ := witness_of_coded γ coded moved
  have notFinite := witness.rank_not_finite γ.succ.succ rfl
  exact le_of_not_gt fun below => notFinite (ω_succ_closed (ω_succ_closed below))

private theorem restrict_one_rank (γ : Ordinal V) {j : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) j)
    (moved : ∃ p ∈ cumulativeLevel (γ.succ.succ : V), ¬At E j p p) :
    ∃ k, CodedElementary (cumulativeLevel (γ.succ : V)) k ∧
      ∃ p ∈ cumulativeLevel (γ.succ : V), ¬At E k p p := by
  let X := cumulativeLevel (γ.succ : V)
  let D := cumulativeLevel (γ.succ.succ : V)
  have power : D = ℘ X := OpenTuring.SetTheory.Rank.level_succ γ.succ
  have transitive := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  have inside : X ∈ D := power.symm ▸ self_mem_power X
  let carrier : Point D := ⟨X, inside⟩
  obtain ⟨f, reads, elementary⟩ := coded.decoded_elementary
  have fixed : f carrier = carrier := largest_fixed transitive elementary carrier fun A inD =>
    mem_power_iff.mp (power ▸ inD)
  have contained : X ⊆ D := transitive.transitive X inside
  have preserves (x : V) (hx : x ∈ X) (y : V) (edge : At E j x y) : y ∈ X := by
    let pt : Point D := ⟨x, contained x hx⟩
    have image := (elementary.mem_iff pt carrier).mp hx
    change (f pt).val ∈ (f carrier).val at image
    rw [fixed] at image
    exact ((reads.at_iff pt y).mp edge) ▸ image
  obtain ⟨x, hx, changes⟩ := moves_below_power transitive reads elementary power moved
  refine ⟨restrictedGraph j X, coded.restrictGraph (OpenTuring.SetTheory.Rank.level_transitive γ.succ) contained inside
    ((reads.at_iff carrier X).mpr (congrArg Subtype.val fixed)) preserves, x.val, hx, ?_⟩
  intro stays
  have same := (reads.at_iff x x.val).mp ((restrictedGraph_at _ _ _ _).mp stays).2.2
  exact changes (Subtype.ext same)

/-- The least rank height admitting a nontrivial embedding is a limit.
If the height were a successor, restriction would give a smaller witness. -/
theorem embedding_at_least_limit (h : V↓[ℒₛₑₜ] ⊧ rankEmbeddingSentence) :
    ∃ γ : Ordinal V, SuccClosed γ ∧ Ordinal.ω (V := V) ≤ γ ∧
      (∃ j : V, CodedElementary (cumulativeLevel (γ.succ.succ : V)) j ∧
        ∃ p ∈ cumulativeLevel (γ.succ.succ : V), ¬At E j p p) ∧
      ∀ δ : Ordinal V, δ < γ → ∀ k : V, CodedElementary (cumulativeLevel (δ.succ.succ : V)) k →
        ∀ x ∈ cumulativeLevel (δ.succ.succ : V), At E k x x := by
  let P (height : V) := ∃ j : V, CodedElementary (cumulativeLevel (SetTheory.succ (SetTheory.succ height))) j ∧
    ∃ p ∈ cumulativeLevel (SetTheory.succ (SetTheory.succ height)), ¬At E j p p
  have defined : ℒₛₑₜ-predicate[V] P := by
    have level := (cumulativeLevel_defines (V := V)).to_definable
    have codes := (codedElementary_defines (V := V)).to_definable
    have edges := At_definable (V := V)
    unfold P
    definability
  obtain ⟨γ, found, least⟩ := exists_minimal P defined (models_iff_embedding.mp h)
  obtain ⟨j, coded, moves⟩ := found
  refine ⟨γ, ?_, embedding_height_infinite γ coded moves, ⟨j, coded, moves⟩, ?_⟩
  · rcases succ_or_closed γ with ⟨β, rfl⟩ | limit
    · exact (not_le_of_gt β.lt_succ (least β (restrict_one_rank β.succ coded moves))).elim
    · exact limit
  · intro δ before k elementary x inside
    by_contra moved
    exact not_le_of_gt before (least δ ⟨k, elementary, x, inside, moved⟩)

end OpenTuring.SetTheory.RankStatement
