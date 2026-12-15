module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.WindowRigidity
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MainRigidityBounds
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.WindowFrameSupports

/-! The upper and lower descents for the actual main placement. Common
atomic truth supplies all flags; the two prepared false marker bits
remove the marked supports and yield the full mixed-graph support. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions
open OpenTuring.SetTheory.Supported OpenTuring.SetTheory.Supported.Tower OpenTuring.SetTheory.Recursion
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open OpenTuring.Encoding.Pairing.Square
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

theorem main_frames_of_flags {radius cutoff : N} {sample placement : V} {truth : N → Prop}
    (enumeration : OrdinalSample.Enumerates (3*radius+6).val sample placement) (large : 6 ≤ radius)
    (bounded : ∀ stage ∈ sample, stage ∈ succ (top : V)) (proper : ∀ stage ∈ sample, stage ≠ 0)
    (window : Window top placement (2*radius))
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff radius (2*radius+5) truth)
    (graph object : N)
    (flagBounds : ∀ tag : Fin 3, Tags.evenCode graph
      (Numerical.binaryValue (OperationTag.flag tag) graph (frameCode object)) < cutoff)
    (flags : ∀ tag, CantorianSelectors.Context.condition ladder top tag
      (flagContext ladder top placement (2*radius) graph object))
    (upperAbsent : znth placement radius.val ∉ MarkerColors.badPaths ladder top (SupportedAlgebra.algebra ladder top)
      placement object.val (2*radius+2).val)
    (lowerAbsent : znth placement radius.val ∉ MarkerColors.badPaths ladder top (SupportedAlgebra.algebra ladder top)
      placement object.val (2*radius+1).val) :
    FrameMembersSupported ladder top placement (2*radius) object 1 ∧
      FrameMembersSupported ladder top placement (2*radius) object 0 ∧
      membersAt ladder top placement (2*radius) object 1 ≤# ladder.level (succ (level placement (2*radius) 4)) := by
  have after : radius ≤ position (2*radius) 4 := by simp [position,two_mul]
  have before : position (2*radius) 4 ≤ 2*radius+5 := by
    simpa only [position,Nat.cast_ofNat] using MainRigidityBounds.upper_end radius
  have upper := ReversedEvaluations.rigid_of_common_truth ladder top enumeration bounded proper window common after before
    (MainRigidityBounds.upper_space radius large) (MainRigidityBounds.upper_padding radius large)
    (MainRigidityBounds.upper_start radius) (MainRigidityBounds.upper_end radius) graph object flagBounds flags
    (by simpa only [MainRigidityBounds.upper_marker] using upperAbsent)
  have lowerPosition : (2*radius-1)+2 = 2*radius+1 := by
    simpa only [show (2-1 : Nat)=1 from rfl,Nat.cast_ofNat,Nat.cast_one] using MainRigidityBounds.lower_add radius large (amount := 2) (by decide)
  have lower := ReversedEvaluations.rigid_of_common_truth ladder top enumeration bounded proper window common after before
    (MainRigidityBounds.lower_space radius large) (MainRigidityBounds.lower_padding radius large)
    (MainRigidityBounds.lower_start radius large) (MainRigidityBounds.lower_end radius large) graph object flagBounds flags
    (by simpa only [MainRigidityBounds.lower_marker radius large,lowerPosition] using lowerAbsent)
  have upperFrame : frameAt ladder top placement (2*radius) object 1 =
      MarkerColors.frameContext (SupportedAlgebra.algebra ladder top) placement object.val (2*radius+2).val := by
    simp only [frameAt,position,Fin.val_one,show (1+1 : Nat)=2 from rfl,Nat.cast_ofNat]
  have lowerFrame : frameAt ladder top placement (2*radius) object 0 =
      MarkerColors.frameContext (SupportedAlgebra.algebra ladder top) placement object.val ((2*radius-1)+2).val := by
    simp only [frameAt,position,Fin.val_zero,Nat.zero_add,Nat.cast_one,lowerPosition]
  refine ⟨?_,?_,?_⟩
  · unfold FrameMembersSupported
    rw [upperFrame]
    exact upper.2.1
  · unfold FrameMembersSupported
    rw [lowerFrame]
    exact lower.2.1
  · have cardinal := upper.2.2
    rw [←upperFrame,frame_members,frame_height] at cardinal
    exact cardinal

theorem main_bounded_flags_have_support {radius cutoff : N} {sample placement : V} {truth : N → Prop}
    (enumeration : OrdinalSample.Enumerates (3*radius+6).val sample placement) (large : 6 ≤ radius)
    (bounded : ∀ stage ∈ sample, stage ∈ succ (top : V)) (proper : ∀ stage ∈ sample, stage ≠ 0)
    (window : Window top placement (2*radius))
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff radius (2*radius+5) truth)
    (absent : ∀ object : N, object < cutoff →
      znth placement radius.val ∉ MarkerColors.badPaths ladder top (SupportedAlgebra.algebra ladder top)
        placement object.val (2*radius+2).val ∧
      znth placement radius.val ∉ MarkerColors.badPaths ladder top (SupportedAlgebra.algebra ladder top)
        placement object.val (2*radius+1).val) :
    BoundedFlagsHaveSupport ladder top placement (2*radius) cutoff := by
  intro graph object _ objectBound flagBounds flags
  have supported := main_frames_of_flags ladder top enumeration large bounded proper window common graph object flagBounds flags
    (absent object objectBound).1 (absent object objectBound).2
  exact window.mixed_support_of_frames object supported.1 supported.2.1

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
