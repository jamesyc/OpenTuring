module
public import OpenTuring.SetTheory.Supported.ConsecutiveRigidityBounds
import Mathlib.Tactic.Ring

/-! Fixed local windows read from an internally finite reversed chain.
The subtraction identities concern arbitrary internal natural positions. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion
open OpenTuring.OmegaInterpretation (arithmeticTranslation model_mem_omega lt_iff_mem)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

theorem sub_fixed_offset (base : N) {source amount : Nat} (inside : amount ≤ source) :
    (base+(source : N))-(amount : N) = base+((source-amount : Nat) : N) := by
  have split : (source : N) = ((source-amount : Nat) : N)+(amount : N) := by
    rw [←Nat.cast_add,Nat.sub_add_cancel inside]
  rw [split,←add_assoc,Arithmetic.add_sub_self]

theorem sub_local_offset (peak index : N) (room : index+4 ≤ peak)
    {amount : Nat} (inside : amount ≤ 4) :
    peak-(index+(amount : N)) = (peak-(index+4))+((4-amount : Nat) : N) := by
  apply Arithmetic.sub_remove_left
  have split : ((4-amount : Nat) : N)+(amount : N) = 4 := by
    rw [←Nat.cast_add,Nat.sub_add_cancel inside]
    rfl
  calc
    peak = (peak-(index+4))+(index+4) := (Arithmetic.sub_add_self_of_le room).symm
    _ = ((peak-(index+4))+((4-amount : Nat) : N))+(index+(amount : N)) := by
      rw [show ((peak-(index+4))+((4-amount : Nat) : N))+(index+(amount : N)) =
        (peak-(index+4))+(index+(((4-amount : Nat) : N)+(amount : N))) by ring,split]

theorem reversed_indexSuccessor (peak index : N) (amount : Nat) :
    reversedPosition peak.val (indexSuccessor amount index.val) = (peak-(index+(amount : N))).val := by
  rw [indexSuccessor_value,reversedPosition_value]

theorem reversed_window_position (peak index : N) (room : index+4 ≤ peak) (slot : Fin 5) :
    reversedPosition peak.val (consecutiveWindow index.val slot) =
      ((peak-(index+4))+(slot.val : N)).val := by
  rw [consecutiveWindow,reversed_indexSuccessor,sub_local_offset peak index room (by omega : 4-slot.val ≤ 4)]
  rw [show 4-(4-slot.val) = slot.val by omega]

theorem reversed_position_available {length : V} (ordinal : IsOrdinal length)
    {peak : N} (inside : peak.val ∈ length) (index : V) : reversedPosition peak.val index ∈ length := by
  change (OpenTuring.OmegaInterpretation.projectOmega peak.val-
    OpenTuring.OmegaInterpretation.projectOmega index).val ∈ length
  rw [Omega.project_value]
  rcases lt_or_eq_of_le (show peak-OpenTuring.OmegaInterpretation.projectOmega index ≤ peak from by simp) with before | same
  · exact ordinal.toIsTransitive.mem_trans ((lt_iff_mem _ _).mp before) inside
  · exact same.symm ▸ inside

end OpenTuring.SetTheory.Supported
