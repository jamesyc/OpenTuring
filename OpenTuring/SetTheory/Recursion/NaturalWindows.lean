module
public import OpenTuring.SetTheory.Recursion.NaturalOffsets
public import Foundation.FirstOrder.SetTheory.Recursion.Seq

/-! Literal agreement of represented placements on an internal interval.
Centers, radii and interval quantifiers range over the host's full omega.
The shift theorem proves child-window containment using arithmetic bounds;
it does not assume agreement at recursively requested positions. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.NaturalWindows
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder
open OpenTuring.OmegaInterpretation (arithmeticTranslation projectOmega model_mem_omega lt_iff_mem)
open NaturalOffsets
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

theorem add_on_left {first second : N} (bound : first ≤ second) (other : N) :
    other+first ≤ other+second := by
  simpa only [add_comm] using _root_.add_le_add_left bound other

theorem add_on_right {first second : N} (bound : first ≤ second) (other : N) :
    first+other ≤ second+other := by
  simpa only [add_comm] using _root_.add_le_add_right bound other

def Within (radius center point : N) : Prop :=
  point ≤ center + radius ∧ center ≤ point + radius

theorem within_self (radius center : N) : Within radius center center := ⟨by simp,by simp⟩

theorem within_mono {small large center point : N} (bound : small ≤ large)
    (inside : Within small center point) : Within large center point :=
  ⟨inside.1.trans (add_on_left bound _),inside.2.trans (add_on_left bound _)⟩

theorem within_trans {first second center middle point : N}
    (one : Within first center middle) (two : Within second middle point) :
    Within (first+second) center point := by
  constructor
  · exact two.1.trans (by simpa only [add_assoc] using add_on_right one.1 second)
  · exact one.2.trans (by simpa only [add_assoc,add_comm second first] using add_on_right two.2 first)

theorem within_aligned {radius center other source target : N}
    (inside : Within radius center source) (aligned : source+other=target+center) :
    Within radius other target := by
  constructor
  · apply le_of_add_le_add_right (a := center)
    calc
      target+center = source+other := aligned.symm
      _ ≤ (center+radius)+other := add_on_right inside.1 other
      _ = (other+radius)+center := by ac_rfl
  · apply le_of_add_le_add_right (a := source)
    calc
      other+source = target+center := by rw [add_comm other source,aligned]
      _ ≤ target+(source+radius) := add_on_left inside.2 target
      _ = (target+radius)+source := by ac_rfl

theorem within_defined : ℒₛₑₜ-relation₃[V]
    (fun radius center point => Within (projectOmega radius) (projectOmega center) (projectOmega point)) := by
  apply Omega.predicate_defined (P := fun inputs : Fin 3 → N => Within (inputs 0) (inputs 1) (inputs 2))
  apply Omega.arithmetic_definable
  unfold Within
  definability

theorem alignment_defined : ℒₛₑₜ-relation₄[V]
    (fun source other target center =>
      projectOmega source + projectOmega other = projectOmega target + projectOmega center) := by
  apply Omega.predicate_defined (P := fun inputs : Fin 4 → N => inputs 0+inputs 1=inputs 2+inputs 3)
  apply Omega.arithmetic_definable
  definability

theorem sum_defined : ℒₛₑₜ-function₂[V]
    (fun first second => (projectOmega first + projectOmega second).val) := by
  exact Omega.liftFunction_defined (f := fun inputs : Fin 2 → N => inputs 0+inputs 1)
    (by definability)

theorem le_defined : ℒₛₑₜ-relation[V] (fun first second => projectOmega first ≤ projectOmega second) := by
  apply Omega.predicate_defined (P := fun inputs : Fin 2 → N => inputs 0 ≤ inputs 1)
  apply Omega.arithmetic_definable
  definability

structure Agree (left right : V) (radius center other : N) : Prop where
  leftLength : lh left ∈ (ω : V)
  rightLength : lh right ∈ (ω : V)
  leftSpace : radius ≤ center
  rightSpace : radius ≤ other
  leftEnd : (center+radius).val ∈ lh left
  rightEnd : (other+radius).val ∈ lh right
  levels : ∀ source target : N, Within radius center source →
    source+other = target+center → znth left source.val = znth right target.val

theorem agree_defined (left right : V) : ℒₛₑₜ-relation₃[V]
    (fun radius center other => Agree left right (projectOmega radius) (projectOmega center) (projectOmega other)) := by
  let _ := within_defined (V := V)
  let _ := alignment_defined (V := V)
  let _ := sum_defined (V := V)
  let _ := le_defined (V := V)
  let _ := Omega.projection_defined (V := V)
  have encoded : ℒₛₑₜ-relation₃[V] (fun radius center other =>
      lh left ∈ (ω : V) ∧ lh right ∈ (ω : V) ∧
      projectOmega radius ≤ projectOmega center ∧ projectOmega radius ≤ projectOmega other ∧
      (projectOmega center+projectOmega radius).val ∈ lh left ∧
      (projectOmega other+projectOmega radius).val ∈ lh right ∧
      ∀ source target : N, Within (projectOmega radius) (projectOmega center) source →
        source+projectOmega other = target+projectOmega center →
          znth left source.val = znth right target.val) := by
    apply Language.Definable.and (Language.Definable.const _)
    apply Language.Definable.and (Language.Definable.const _)
    apply Language.Definable.and
      (Language.DefinableRel.comp (hP := le_defined)
        (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1))
    apply Language.Definable.and
      (Language.DefinableRel.comp (hP := le_defined)
        (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 2))
    apply Language.Definable.and
      (Language.DefinableRel.comp (hP := Language.Definable.mem)
        (Language.DefinableFunction.const (lh left))
        (Language.DefinableFunction₂.comp (hF := sum_defined)
          (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 0)))
    apply Language.Definable.and
      (Language.DefinableRel.comp (hP := Language.Definable.mem)
        (Language.DefinableFunction.const (lh right))
        (Language.DefinableFunction₂.comp (hF := sum_defined)
          (Language.DefinableFunction.projection 2) (Language.DefinableFunction.projection 0)))
    apply Omega.all_defined
    apply Omega.all_defined
    apply Language.Definable.imp
      (Language.DefinableRel₃.comp (hP := within_defined)
        (Language.DefinableFunction.projection 2) (Language.DefinableFunction.projection 3)
        (Language.DefinableFunction.projection 1))
    apply Language.Definable.imp
      (Language.DefinableRel₄.comp (hP := alignment_defined)
        (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 4)
        (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 3))
    exact Language.DefinableRel.comp
      (Language.DefinableFunction₂.comp (F := znth) (Language.DefinableFunction.const left)
        (Language.DefinableFunction₁.comp (hF := Omega.projection_defined) (Language.DefinableFunction.projection 1)))
      (Language.DefinableFunction₂.comp (F := znth) (Language.DefinableFunction.const right)
        (Language.DefinableFunction₁.comp (hF := Omega.projection_defined) (Language.DefinableFunction.projection 0)))
  apply encoded.of_iff
  intro inputs
  exact ⟨fun agree => ⟨agree.leftLength,agree.rightLength,agree.leftSpace,agree.rightSpace,
    agree.leftEnd,agree.rightEnd,agree.levels⟩,
    fun ⟨leftLength,rightLength,leftSpace,rightSpace,leftEnd,rightEnd,levels⟩ =>
      ⟨leftLength,rightLength,leftSpace,rightSpace,leftEnd,rightEnd,levels⟩⟩

namespace Agree
variable {left right : V}
variable {radius center other : arithmeticTranslation.Model V}
variable (agreement : Agree left right radius center other)
include agreement

theorem left_mem {point : N} (bound : point ≤ center+radius) : point.val ∈ lh left := by
  rcases lt_or_eq_of_le bound with smaller | same
  · exact (IsOrdinal.nat agreement.leftLength).toIsTransitive.transitive _ agreement.leftEnd _
      ((lt_iff_mem _ _).mp smaller)
  · exact same.symm ▸ agreement.leftEnd

theorem right_mem {point : N} (bound : point ≤ other+radius) : point.val ∈ lh right := by
  rcases lt_or_eq_of_le bound with smaller | same
  · exact (IsOrdinal.nat agreement.rightLength).toIsTransitive.transitive _ agreement.rightEnd _
      ((lt_iff_mem _ _).mp smaller)
  · exact same.symm ▸ agreement.rightEnd

theorem centers : znth left center.val = znth right other.val :=
  agreement.levels center other (within_self radius center) (add_comm _ _)

theorem symm : Agree right left radius other center where
  leftLength := agreement.rightLength
  rightLength := agreement.leftLength
  leftSpace := agreement.rightSpace
  rightSpace := agreement.leftSpace
  leftEnd := agreement.rightEnd
  rightEnd := agreement.leftEnd
  levels source target inside aligned :=
    (agreement.levels target source (within_aligned inside aligned) aligned.symm).symm

theorem mono {smaller : N} (bound : smaller ≤ radius) : Agree left right smaller center other where
  leftLength := agreement.leftLength
  rightLength := agreement.rightLength
  leftSpace := bound.trans agreement.leftSpace
  rightSpace := bound.trans agreement.rightSpace
  leftEnd := agreement.left_mem (add_on_left bound center)
  rightEnd := agreement.right_mem (add_on_left bound other)
  levels source target inside aligned := agreement.levels source target (within_mono bound inside) aligned

theorem shifted {offset : Int} {childRadius : N}
    (contained : childRadius + (offset.natAbs : N) ≤ radius) :
    Agree left right childRadius (move offset center) (move offset other) := by
  have magnitude : (offset.natAbs : N) ≤ radius := le_trans (by simp) contained
  have leftAllowed := permitted_of_radius magnitude agreement.leftSpace
  have rightAllowed := permitted_of_radius magnitude agreement.rightSpace
  have leftNear : Within (offset.natAbs : N) center (move offset center) :=
    ⟨move_upper (le_refl _),move_lower (le_refl _) leftAllowed⟩
  have rightNear : Within (offset.natAbs : N) other (move offset other) :=
    ⟨move_upper (le_refl _),move_lower (le_refl _) rightAllowed⟩
  have leftAvailable : childRadius ≤ move offset center := by
    exact le_of_add_le_add_right ((contained.trans agreement.leftSpace).trans leftNear.2)
  have rightAvailable : childRadius ≤ move offset other := by
    exact le_of_add_le_add_right ((contained.trans agreement.rightSpace).trans rightNear.2)
  have leftBound : move offset center+childRadius ≤ center+radius := by
    calc
      move offset center+childRadius ≤ center+(offset.natAbs : N)+childRadius := add_on_right leftNear.1 _
      _ = center+(childRadius+(offset.natAbs : N)) := by simp only [add_assoc,add_comm (offset.natAbs : N) childRadius]
      _ ≤ center+radius := add_on_left contained _
  have rightBound : move offset other+childRadius ≤ other+radius := by
    calc
      move offset other+childRadius ≤ other+(offset.natAbs : N)+childRadius := add_on_right rightNear.1 _
      _ = other+(childRadius+(offset.natAbs : N)) := by simp only [add_assoc,add_comm (offset.natAbs : N) childRadius]
      _ ≤ other+radius := add_on_left contained _
  refine ⟨agreement.leftLength,agreement.rightLength,leftAvailable,rightAvailable,
    agreement.left_mem leftBound,agreement.right_mem rightBound,?_⟩
  intro source target inside aligned
  apply agreement.levels source target
  · have expanded : Within ((offset.natAbs : N)+childRadius) center source := within_trans leftNear inside
    exact within_mono (by simpa only [add_comm] using contained) expanded
  · exact move_alignment leftAllowed rightAllowed aligned

theorem shift_entries {offset : Int} (magnitude : (offset.natAbs : N) ≤ radius) :
    shift offset center.val ∈ lh left ∧ shift offset other.val ∈ lh right ∧
      znth left (shift offset center.val) = znth right (shift offset other.val) := by
  have leftAllowed := permitted_of_radius magnitude agreement.leftSpace
  have rightAllowed := permitted_of_radius magnitude agreement.rightSpace
  rw [shift_value offset center leftAllowed,shift_value offset other rightAllowed]
  refine ⟨agreement.left_mem (move_upper magnitude),agreement.right_mem (move_upper magnitude),?_⟩
  apply agreement.levels _ _ ⟨move_upper magnitude,move_lower magnitude leftAllowed⟩
  exact move_alignment leftAllowed rightAllowed (add_comm _ _)

end Agree
end OpenTuring.SetTheory.Recursion.NaturalWindows
