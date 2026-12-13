module
public import OpenTuring.SetTheory.Classes.Coded.Extension
public import OpenTuring.SetTheory.Classes.Coded.SatisfactionAbsoluteness
public import OpenTuring.Theory.I0.Iteration.Rank.PowerRestriction
public import OpenTuring.SetTheory.Rank.CodedEmbedding
public import OpenTuring.SetTheory.Classes.TransitiveClassStages
public import OpenTuring.SetTheory.Classes.FiniteConstructibleSubsets
public import OpenTuring.SetTheory.Coding.AssignmentCode
public import OpenTuring.SetTheory.Coding.CodedElementarity
public import OpenTuring.SetTheory.Classes.Coded.Sequences
public import OpenTuring.SetTheory.Classes.Coded.TupleSemantics
public import OpenTuring.SetTheory.Rank.CodedLevels
public import OpenTuring.SetTheory.Classes.TransitiveClass
public import OpenTuring.SetTheory.Rank.FoundationSemantics
public import Mathlib.Order.Defs.PartialOrder

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- At a successor height the carrier itself has double-successor
rank. Only a successor-closed height requires passing to an extension. -/
theorem rank_or_limit_height {height κ lower X U graph : V} (w : OpenTuring.Theory.I0.Iteration.Witness height κ lower X U graph) :
    (V↓[ℒₛₑₜ] ⊧ RankStatement.rankEmbeddingSentence) ∨
      OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal := by
  rcases OpenTuring.SetTheory.Rank.succ_or_closed w.heightOrdinal.toOrdinal with ⟨β, shape⟩ | closed
  · obtain ⟨j, coded, inside, moves⟩ := w.restricts_carrier
    have exactRank : X = cumulativeLevel (β.succ.succ : V) :=
      w.carrier.trans (congrArg (fun a : V => cumulativeLevel (SetTheory.succ a)) (congrArg Ordinal.val shape))
    refine .inl (RankStatement.models_iff_embedding.mpr ⟨β, j, ?_⟩)
    rw [← exactRank]
    exact ⟨coded, κ, inside, moves⟩
  · exact .inr closed

end OpenTuring.SetTheory.RelativeHierarchy
