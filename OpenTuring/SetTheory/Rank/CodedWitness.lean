module
public import OpenTuring.SetTheory.Coding.AssignmentCode
public import OpenTuring.SetTheory.Choice.CodedClosedChoice
public import OpenTuring.SetTheory.Rank.CodedStage
public import Init.Core
public import Init.Prelude
public import OpenTuring.SetTheory.Rank.FoundationSemantics

@[expose] public section

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.RankStatement
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode

variable {V : Type} [SetStructure V]

local notation "E" => (fun (x y : V) => x ∈ y)

theorem edge_iff_at (g x y : V) : ClosedChoice.Edge g x y ↔ At E g x y := Iff.rfl

def IdentityTransfer (D j C : V) : Prop :=
  ∀ R ∈ C, (∃ e ∈ R, ∀ x ∈ D, At E e x x) → j ∈ R

structure Witness (D j U C : V) : Prop where
  rank : ∃ L : V, (∀ a ∈ L, RankStage.Equation L a) ∧ D ∈ L
  truth : TruthSets E D U C
  identity : IdentityTransfer D j C
  moved : RankStage.Filled D j U

/-- The filled parent clause witnesses actual movement by the decoded
self-map. The graph's values are total on the represented domain. -/
theorem Witness.moved_map {D j U C : V} (w : Witness D j U C) (ops : SetOperations E) :
    ∃ f : Domain E D → Domain E D, Encodes E D j f ∧ ∃ x, f x ≠ x := by
  obtain ⟨f, represents⟩ := (is_map_iff_encodes ops).mp ((w.truth.codes j).mp w.moved.2)
  obtain ⟨p, inD, noLoop, _⟩ := w.moved.1
  let x : Domain E D := ⟨p, inD⟩
  refine ⟨f, represents, x, ?_⟩
  intro fixed
  exact noLoop ((edge_iff_at j p p).mpr ((represents.at_iff x p).mpr (congrArg Subtype.val fixed)))

end OpenTuring.SetTheory.RankStatement
