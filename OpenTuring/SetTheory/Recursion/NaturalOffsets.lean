module
public import OpenTuring.SetTheory.Recursion.OmegaDefinability

/-! Signed, externally specified offsets of arbitrary internal natural
positions. A negative result is represented by the sentinel omega, never by
truncated zero. Thus testing membership in an internally finite window
correctly detects unavailable child positions. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.NaturalOffsets
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder
open OpenTuring.OmegaInterpretation (arithmeticTranslation projectOmega model_mem_omega lt_iff_mem)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

def permitted (offset : Int) (position : N) : Prop := ((-offset).toNat : N) ≤ position

noncomputable def move (offset : Int) (position : N) : N :=
  position + (offset.toNat : N) - ((-offset).toNat : N)

@[simp] theorem move_ofNat (amount : Nat) (position : N) :
    move (Int.ofNat amount) position = position+(amount : N) := by
  simp [move]

@[simp] theorem move_negSucc (amount : Nat) (position : N) :
    move (Int.negSucc amount) position = position-((amount+1 : Nat) : N) := by
  simp [move]

@[simp] theorem move_one (position : N) : move (1 : Int) position = position+1 := by
  simp [move]

noncomputable def shift (offset : Int) (position : V) : V := by
  classical
  exact if position ∈ (ω : V) ∧ permitted offset (projectOmega position) then
    (move offset (projectOmega position)).val else ω

theorem permitted_defined (offset : Int) :
    ℒₛₑₜ-predicate[V] (fun position => permitted offset (projectOmega position)) := by
  apply Omega.predicate_defined (P := fun inputs : Fin 1 → N => permitted offset (inputs 0))
  apply Omega.arithmetic_definable
  unfold permitted
  definability

theorem move_defined (offset : Int) :
    ℒₛₑₜ-function₁[V] (fun position => (move offset (projectOmega position)).val) := by
  apply Omega.liftFunction_defined (f := fun inputs : Fin 1 → N => move offset (inputs 0))
  apply Omega.arithmetic_definable
  unfold move
  definability

theorem shift_defined (offset : Int) : ℒₛₑₜ-function₁[V] (shift offset) := by
  have guard : ℒₛₑₜ-predicate[V] (fun position =>
      position ∈ (ω : V) ∧ permitted offset (projectOmega position)) :=
    (show ℒₛₑₜ-predicate[V] (fun position => position ∈ (ω : V)) from by definability).and
      (permitted_defined offset)
  have condition : ℒₛₑₜ-relation[V] (fun output position =>
      ((position ∈ (ω : V) ∧ permitted offset (projectOmega position)) ∧
        output = (move offset (projectOmega position)).val) ∨
      (¬(position ∈ (ω : V) ∧ permitted offset (projectOmega position)) ∧ output = ω)) := by
    apply Language.Definable.or
    · apply Language.Definable.and
      · exact Language.DefinablePred.comp (hP := guard) (Language.DefinableFunction.projection 1)
      · exact Language.DefinableRel.comp (Language.DefinableFunction.projection 0)
          (Language.DefinableFunction₁.comp (hF := move_defined offset) (Language.DefinableFunction.projection 1))
    · apply Language.Definable.and
      · exact (Language.DefinablePred.comp (hP := guard) (Language.DefinableFunction.projection 1)).not
      · exact Language.DefinableRel.comp (Language.DefinableFunction.projection 0)
          (Language.DefinableFunction.const (ω : V))
  apply condition.of_iff
  intro inputs
  change inputs 0 = shift offset (inputs 1) ↔ _
  unfold shift
  split <;> simp_all

theorem shift_value (offset : Int) (position : N) (allowed : permitted offset position) :
    shift offset position.val = (move offset position).val := by
  simp only [shift,model_mem_omega,Omega.project_value,true_and,allowed,ite_true]

@[simp] theorem shift_one (position : N) : shift (1 : Int) position.val = (position+1).val := by
  rw [shift_value 1 position (by simp [permitted])]
  simp [move]

theorem shift_missing (offset : Int) (position : N) (absent : ¬permitted offset position) :
    shift offset position.val = (ω : V) := by
  simp only [shift,model_mem_omega,Omega.project_value,true_and,absent,ite_false]

theorem shift_nonnumber (offset : Int) {position : V} (absent : position ∉ (ω : V)) :
    shift offset position = (ω : V) := by
  simp only [shift,absent,false_and,ite_false]

theorem sentinel_outside {length : V} (finite : length ∈ (ω : V)) : (ω : V) ∉ length :=
  fun impossible => mem_asymm finite impossible

theorem shift_in_window {offset : Int} {position length : N} :
    shift offset position.val ∈ length.val ↔
      permitted offset position ∧ move offset position < length := by
  classical
  by_cases allowed : permitted offset position
  · rw [shift_value offset position allowed]
    exact ⟨fun h => ⟨allowed,(lt_iff_mem _ _).mpr h⟩,fun h => (lt_iff_mem _ _).mp h.2⟩
  · rw [shift_missing offset position allowed]
    simp only [sentinel_outside (model_mem_omega length),allowed,false_and]

theorem move_equation (offset : Int) (position : N) (allowed : permitted offset position) :
    move offset position + ((-offset).toNat : N) = position + (offset.toNat : N) :=
  Arithmetic.sub_add_self_of_le (allowed.trans (by simp))

theorem permitted_of_radius {offset : Int} {position radius : N}
    (magnitude : (offset.natAbs : N) ≤ radius) (available : radius ≤ position) : permitted offset position := by
  apply le_trans (b := (offset.natAbs : N))
  · exact Nat.cast_le.mpr (show (-offset).toNat ≤ offset.natAbs by cases offset <;> simp)
  · exact magnitude.trans available

theorem move_upper {offset : Int} {position radius : N}
    (magnitude : (offset.natAbs : N) ≤ radius) : move offset position ≤ position + radius := by
  cases offset with
  | ofNat amount =>
    change (amount : N) ≤ radius at magnitude
    rw [move_ofNat]
    simpa only [add_comm] using _root_.add_le_add_left magnitude position
  | negSucc amount =>
    rw [move_negSucc]
    calc
      position-((amount+1 : Nat) : N) ≤ position := Arithmetic.sub_le_self _ _
      _ ≤ position+radius := by simp

theorem move_lower {offset : Int} {position radius : N}
    (magnitude : (offset.natAbs : N) ≤ radius) (allowed : permitted offset position) :
    position ≤ move offset position + radius := by
  cases offset with
  | ofNat amount =>
    rw [move_ofNat]
    exact le_trans (a := position) (b := position+(amount : N)) (by simp) (by simp)
  | negSucc amount =>
    change ((amount+1 : Nat) : N) ≤ radius at magnitude
    change ((amount+1 : Nat) : N) ≤ position at allowed
    rw [move_negSucc]
    calc
      position = position-((amount+1 : Nat) : N)+((amount+1 : Nat) : N) :=
        (Arithmetic.sub_add_self_of_le allowed).symm
      _ ≤ position-((amount+1 : Nat) : N)+radius := by
        simpa only [add_comm] using _root_.add_le_add_left magnitude (position-((amount+1 : Nat) : N))

theorem move_alignment {offset : Int} {left right source target : N}
    (leftAllowed : permitted offset left) (rightAllowed : permitted offset right)
    (aligned : source + move offset right = target + move offset left) :
    source + right = target + left := by
  apply add_right_cancel (b := (offset.toNat : N))
  calc
    source + right + (offset.toNat : N) = source + (move offset right + ((-offset).toNat : N)) := by
      rw [move_equation offset right rightAllowed,add_assoc]
    _ = target + (move offset left + ((-offset).toNat : N)) := by rw [←add_assoc,aligned,add_assoc]
    _ = target + left + (offset.toNat : N) := by rw [move_equation offset left leftAllowed,add_assoc]

end OpenTuring.SetTheory.Recursion.NaturalOffsets
