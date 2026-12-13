module
public import OpenTuring.SetTheory.Coding.AssignmentCode
public import OpenTuring.SetTheory.Coding.CanonicalTruthFamily
public import OpenTuring.SetTheory.Coding.CodedElementarity
public import OpenTuring.SetTheory.Coding.SetAssignments
public import OpenTuring.SetTheory.Coding.TruthDefinability
public import OpenTuring.SetTheory.Coding.TruthFamily
public import OpenTuring.SetTheory.Coding.TruthOperations
public import OpenTuring.SetTheory.Rank.CodedLevels
public import OpenTuring.SetTheory.Rank.CodedWitness
public import Init.Core
public import Init.Prelude
public import OpenTuring.SetTheory.Rank.FoundationSemantics

@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.RankStatement
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode OpenTuring.SetTheory.Coding.SetAssignments


variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)
local notation "diagonal" => OpenTuring.SetTheory.Coding.SetAssignments.identity

/-- The canonical relative truth family satisfies the archive's comparison
clause for any internally elementary self-embedding. -/
theorem truth_family_of_coded {D j : V} (elementary : CodedElementary D j) :
    ∃ U C : V, j ∈ U ∧ TruthSets E D U C ∧ IdentityTransfer D j C := by
  let U := assignments D
  let C := generated D U
  have compare := ((generatedComparison_iff_identity D j).mp elementary.generatedComparison).2
  refine ⟨U, C, elementary.1, generated_truthSets D, ?_⟩
  intro R hR witnessed
  obtain ⟨e, hE, fixed⟩ := witnessed
  have eU : e ∈ U := ((mem_generated R D U).mp hR).1 _ hE
  have values (x : V) (hx : x ∈ D) (y : V) : At E e x y ↔ At E (diagonal D) x y := by
    obtain ⟨image, actual, unique⟩ := ((mem_universe D e).mp eU).2 ⟨x, hx⟩
    rw [diagonal_at]
    constructor
    · intro edge
      exact ⟨hx, (unique y edge).trans (unique x (fixed x hx)).symm⟩
    · rintro ⟨_, same⟩
      rw [same]
      exact fixed x hx
  exact compare R hR ((generated_respects_values hR eU (identity_mem_universe D) values).mp hE)

end OpenTuring.SetTheory.RankStatement
