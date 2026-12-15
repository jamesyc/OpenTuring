module
public import OpenTuring.SetTheory.Rank.MovedSupersetCore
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

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem some_moved {D j : V} {f : Map D} (code : Encodes E D j f)
    (moves : ∃ p ∈ D, ¬At E j p p) : ∃ p, f p ≠ p := by
  obtain ⟨p, hp, moves⟩ := moves
  let pt : Point D := ⟨p, hp⟩
  exact ⟨pt, fun eq => moves ((code.at_iff pt p).mpr (congrArg Subtype.val eq))⟩

private theorem moves_below_power {D j : V} (transitive : IsTransitive D) {f : Map D} (code : Encodes E D j f)
    (elementary : OpenTuring.FirstOrder.MembershipFragment.Elementary (domainMem D) f) {R : V} (shape : D = ℘ R)
    (moved : ∃ p ∈ D, ¬At E j p p) : ∃ x : Point D, x.val ∈ R ∧ f x ≠ x :=
  OpenTuring.SetTheory.Rank.exists_moved_in_power_base transitive shape f elementary.mem_iff
    (some_moved code moved)

private theorem filled_of_elementary (γ : Ordinal V) {j : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) j)
    (moves : ∃ x ∈ cumulativeLevel (γ.succ.succ : V), ¬At E j x x)
    {U : V} (atU : j ∈ U) : RankStage.Filled (cumulativeLevel (γ.succ.succ : V)) j U := by
  let D := cumulativeLevel (γ.succ.succ : V)
  let R := cumulativeLevel (γ.succ : V)
  let W := cumulativeLevel (γ : V)
  have DPower : D = ℘ R := OpenTuring.SetTheory.Rank.level_succ γ.succ
  have RPower : R = ℘ W := OpenTuring.SetTheory.Rank.level_succ γ
  have transitive : IsTransitive D := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  obtain ⟨f, code, elementary⟩ := coded.decoded_elementary
  have rIn : R ∈ D := DPower.symm ▸ self_mem_power R
  let Rpoint : Point D := ⟨R, rIn⟩
  have rFixed : f Rpoint = Rpoint := largest_fixed transitive elementary Rpoint fun x hx =>
    mem_power_iff.mp (DPower ▸ hx)
  have fixesPowerBase (out A : Point D) (power : A.val = ℘ out.val) (fixedA : f A = A) :
      f out = out := by
    apply Subtype.ext
    have union : out.val = ⋃ˢ A.val := by rw [power, union_power]
    have preserved := RelativeSetOperations.preserves_union transitive elementary (out := out) (A := A) union
    rw [fixedA] at preserved
    exact preserved.trans union.symm
  obtain ⟨q, moved, covers⟩ := OpenTuring.SetTheory.Rank.exists_moved_superset_of_local_rank_map γ
    f rIn rFixed elementary.mem_iff fixesPowerBase
    (fun out A x => RelativeSetOperations.preserves_delete transitive elementary (out := out) (A := A) (x := x))
    (fun out A x => RelativeSetOperations.preserves_insert transitive elementary (out := out) (A := A) (x := x))
    (some_moved code moves)
  refine ⟨⟨q.val, q.property, fun loop => moved (Subtype.ext ((code.at_iff q _).mp loop)), ?_⟩, atU⟩
  intro a hA b hB z hz
  change a ∈ D at hA
  rw [DPower, mem_power_iff] at hA
  have inR := hA b hB
  rw [RPower, mem_power_iff] at inR
  exact covers z (inR z hz)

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
