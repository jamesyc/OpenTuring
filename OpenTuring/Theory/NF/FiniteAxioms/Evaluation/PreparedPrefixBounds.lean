module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.PreparedPlacementMarkers
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.WindowRigidity
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.WindowCanonicalDomains
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MainRigidityBounds
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.WindowFrameSupports
import Mathlib.Tactic.Ring

/-! The auxiliary placement gives the actual uniform bound for all
canonical indices of the main evaluated member set. The low injection
comes from marked-support descent and preparation; successive concrete
flag relations carry its canonical domain to the high source position. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Order OpenTuring.SetTheory.Classes
open OpenTuring.SetTheory.Supported OpenTuring.SetTheory.Supported.Tower
open OpenTuring.Calculus.RelationEquations OpenTuring.SquareRepresentation
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open OpenTuring.Encoding.Pairing.Square
open SupportedWindow
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => Subtype P
local notation "N" => arithmeticTranslation.Model (Subtype P)
attribute [local irreducible] arithmeticTranslation
variable {order : DefinableGlobalWellOrder (Subtype P)} (ladder : ClosedLadder order) (top : Ordinal (Subtype P))

theorem prepared_prefix_domain_bound {A : Type u} {M : Algebra A} (square : SquareContext M V)
    (readsMembership : ∀ x y : V, square.mem x y ↔ x ∈ y)
    (allOrdinals : ∀ x : V, IsOrdinal x → P x) (hasOmega : P (ω : V))
    {host admitted : A} {table first second dividing : V}
    (hostReading : ∀ point, square.square.rel host point point ↔ P point)
    (cutoff graph object : N) (objectBound : object < cutoff)
    (prepared : square.PreparationWitness host admitted (ω : V) (10*cutoff+15).val.val
      (firstPalette cutoff.val).val (top : Point).val
      (firstSampleColorGraph ladder top (SupportedAlgebra.algebra ladder top)
        (SupportedAlgebra.membership ladder top) (SupportedAlgebra.membership_defined ladder top)
        (℘ (top : Point)) (10*cutoff+15).val cutoff.val (5*cutoff+6).val).val
      table first second dividing)
    {main sample placement : Point} {truth : N → Prop}
    (mainWindow : Window top main (2*(5*cutoff+6)))
    (mainCommon : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      main cutoff (5*cutoff+6) (2*(5*cutoff+6)+5) truth)
    (enumeration : OrdinalSample.Enumerates (5*(5*cutoff+6)+13).val sample placement)
    (inFirst : OpenTuring.SetTheory.Membership.Subset square.mem sample.val first)
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff (5*cutoff+6) (4*(5*cutoff+6)+10) truth)
    (flagBounds : ∀ tag : Fin 3, Tags.evenCode graph
      (Numerical.binaryValue (OperationTag.flag tag) graph (frameCode object)) < cutoff)
    (flags : ∀ tag, CantorianSelectors.Context.condition ladder top tag
      (flagContext ladder top main (2*(5*cutoff+6)) graph object)) :
    CanonicalEnumeration.domain order (membersAt ladder top placement (4*(5*cutoff+6)+6) object 0) ⊆
      order.subsetPredecessorBound (ladder.level (succ (znth placement (2*(5*cutoff+6)+4).val))) := by
  let radius : N := 5*cutoff+6
  have large : 6 ≤ radius := SampleBounds.radius_ge_six cutoff
  have bounded (point : Point) (inside : point ∈ sample) : point ∈ succ (top : Point) :=
    mem_succ_iff.mpr (.inr ((readsMembership point.val (top : Point).val).mp
      (prepared.1 point.val (inFirst point.val ((readsMembership point.val sample.val).mpr inside)))))
  have proper (point : Point) (inside : point ∈ sample) : point ≠ 0 := by
    intro zero
    have nonzero := (prepared.2.1 point.val (inFirst point.val ((readsMembership point.val sample.val).mpr inside))).2
    apply nonzero
    apply (square.empty_unique point.val).mp
    intro member contains
    have emptyPoint : point.val = (∅ : V) := by rw [zero]; exact TransitiveClass.empty_val
    exact not_mem_empty (emptyPoint ▸ (readsMembership member point.val).mp contains)
  have highEndpoint : (4*radius+5)+8 < 5*radius+13 := by
    have positive : (0 : N) < radius := (show (0 : N) < 6 by norm_num).trans_le large
    convert Arithmetic.add_lt_add 0 radius (4*radius+13) positive using 1 <;> ring
  have highWindow : Window top placement (4*radius+5) :=
    window_of_enumeration enumeration (by simp) highEndpoint bounded proper
  have mainAfter : radius ≤ position (2*radius) 4 := by simp [position,two_mul]
  have mainBefore : position (2*radius) 4 ≤ 2*radius+5 := by
    simpa only [position,Nat.cast_ofNat] using MainRigidityBounds.upper_end radius
  have highAfter : radius ≤ position (4*radius+5) 4 := by
    simp [position,show 4*radius = radius+radius+radius+radius by ring,add_assoc]
  have highBefore : position (4*radius+5) 4 ≤ 4*radius+10 := by
    simp only [position,Nat.cast_ofNat,add_assoc,show (5 : N)+4=9 by norm_num]
    exact NaturalWindows.add_on_left (by norm_num : (9 : N) ≤ 10) _
  have highFlags : ∀ tag, CantorianSelectors.Context.condition ladder top tag
      (flagContext ladder top placement (4*radius+5) graph object) := by
    intro tag
    apply (highWindow.common_flag_condition common tag graph object (flagBounds tag) highAfter highBefore).mp
    exact (mainWindow.common_flag_condition mainCommon tag graph object (flagBounds tag) mainAfter mainBefore).mpr (flags tag)
  have fits : radius+(2*radius+3) ≤ 5*radius+13 := by
    rw [show radius+(2*radius+3)=3*radius+3 by ring]
    exact (SampleBounds.affine_lt radius (by decide : 3 ≤ 5) (by decide : 3 < 13)).le
  have absent := (prepared_slice_markers_absent ladder top square readsMembership allOrdinals hasOmega hostReading
    cutoff object objectBound prepared (5*radius+13) radius enumeration inFirst fits).1
  change znth placement radius.val ∉ badPaths ladder top (SupportedAlgebra.algebra ladder top)
    placement object.val (radius+radius+2).val at absent
  have lowPadding : 2*radius+8 < 5*radius+13 :=
    SampleBounds.affine_lt radius (by decide) (by decide)
  have lowEnd : 2*radius+4 ≤ 4*radius+10 :=
    (SampleBounds.affine_lt radius (by decide : 2 ≤ 4) (by decide : 4 < 10)).le
  have low := ReversedEvaluations.rigid_of_common_truth ladder top enumeration bounded proper highWindow common
    highAfter highBefore (MainRigidityBounds.upper_space radius large) lowPadding
    (MainRigidityBounds.upper_start radius) lowEnd graph object flagBounds highFlags
    (by simpa only [MainRigidityBounds.upper_marker,show radius+radius=2*radius by ring] using absent)
  have contextEq : frameAt ladder top placement (2*radius) object 1 =
      frameContext (SupportedAlgebra.algebra ladder top) placement object.val (2*radius+2).val := by
    simp only [frameAt,position,Fin.val_one,show (1+1 : Nat)=2 from rfl,Nat.cast_ofNat]
  have lowCardinal := low.2.2
  rw [←contextEq,frame_members,frame_height] at lowCardinal
  have lowMember : membersAt ladder top placement (2*radius+1) object 0 = membersAt ladder top placement (2*radius) object 1 := by
    rw [←membersAtPosition_read ladder top placement object (2*radius+1) 0,
      ←membersAtPosition_read ladder top placement object (2*radius) 1]
    simp only [Nat.cast_zero,Nat.cast_one,add_zero]
  have lowInjection : membersAt ladder top placement (2*radius+1) object 0 ≤#
      ladder.level (succ (znth placement (2*radius+4).val)) := by
    rw [lowMember]
    simpa only [Fin.val_one,show (1+3 : Nat)=4 from rfl,level,position,Nat.cast_ofNat] using lowCardinal
  have domainPadding : (2*radius+1)+(2*radius+5)+8 < 5*radius+13 := by
    have oneBefore : (1 : N) < radius := (show (1 : N) < 6 by norm_num).trans_le large
    convert Arithmetic.add_lt_add 1 radius (4*radius+13) oneBefore using 1 <;> ring
  have space : (5 : N) ≤ 2*radius+1 :=
    (show (5 : N) ≤ 6 by norm_num).trans (large.trans (by simp [two_mul]))
  have intervalStart : radius ≤ (2*radius+1)+4 := by simp [two_mul,add_assoc]
  have intervalEnd : (2*radius+1)+(2*radius+5)+4 ≤ 4*radius+10 := by
    rw [show (2*radius+1)+(2*radius+5)+4=4*radius+10 by ring]
  have result := domain_bound_of_common_truth ladder top enumeration bounded proper highWindow common highAfter highBefore
    space domainPadding intervalStart intervalEnd graph object flagBounds highFlags lowInjection
  simpa only [show (2*radius+1)+(2*radius+5)=4*radius+6 by ring] using result

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
