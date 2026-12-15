module
public import Std

/-! The literal displacement table for the thirty-two finite-evaluation
symbols (the supplied note, printed page 76). The six numerical displacement
codes are separate from their signed offsets. Both arguments receive a shift,
including arguments ignored by a selector's defining condition. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation

inductive Displacement where
  | same | downOne | downTwo | upOne | upTwo | upThree
  deriving DecidableEq, Repr

namespace Displacement

def code : Displacement → Fin 6
  | .same => 0
  | .downOne => 1
  | .downTwo => 2
  | .upOne => 3
  | .upTwo => 4
  | .upThree => 5

def offset : Displacement → Int
  | .same => 0
  | .downOne => -1
  | .downTwo => -2
  | .upOne => 1
  | .upTwo => 2
  | .upThree => 3

def ofCode (value : Fin 6) : Displacement :=
  (⟨#[.same,.downOne,.downTwo,.upOne,.upTwo,.upThree],rfl⟩ : Vector Displacement 6).get value

@[simp] theorem ofCode_code (shift : Displacement) : ofCode shift.code = shift := by cases shift <;> rfl
@[simp] theorem code_ofCode (value : Fin 6) : (ofCode value).code = value := by revert value; decide

theorem offset_lower (shift : Displacement) : -2 ≤ shift.offset := by cases shift <;> decide
theorem offset_upper (shift : Displacement) : shift.offset ≤ 3 := by cases shift <;> decide

def shift (position : Nat) (displacement : Displacement) : Option Nat :=
  match displacement with
  | .same => some position
  | .downOne => if 1 ≤ position then some (position-1) else none
  | .downTwo => if 2 ≤ position then some (position-2) else none
  | .upOne => some (position+1)
  | .upTwo => some (position+2)
  | .upThree => some (position+3)

/-- Shifting records the signed change and never truncates a negative position
back to zero. Availability of the placement itself is a separate condition. -/
theorem shift_iff (position target : Nat) (displacement : Displacement) :
    displacement.shift position = some target ↔ (target : Int) = position + displacement.offset := by
  cases displacement <;> simp [shift,offset] <;> omega

end Displacement

def firstTable : Vector Displacement 32 := ⟨#[
  .downOne,.downOne,.same,.same,.downOne,.downTwo,.downTwo,.downTwo,
  .upThree,.same,.same,.same,.upOne,.upTwo,.upTwo,.upOne,
  .downOne,.upOne,.downOne,.same,.same,.upOne,.downTwo,.downOne,
  .downOne,.downOne,.upThree,.upThree,.upThree,.upThree,.upThree,.upThree],rfl⟩

def secondTable : Vector Displacement 32 := ⟨#[
  .same,.downOne,.same,.same,.same,.same,.same,.same,
  .same,.same,.same,.same,.upOne,.same,.same,.same,
  .upThree,.upOne,.same,.same,.same,.upTwo,.downTwo,.downOne,
  .downOne,.downOne,.upThree,.upThree,.upThree,.upThree,.upThree,.upThree],rfl⟩

def firstShift (tag : Fin 32) : Displacement := firstTable.get tag
def secondShift (tag : Fin 32) : Displacement := secondTable.get tag

theorem first_codes : firstTable.map Displacement.code =
    (⟨#[1,1,0,0,1,2,2,2,5,0,0,0,3,4,4,3,1,3,1,0,0,3,2,1,1,1,5,5,5,5,5,5],rfl⟩ : Vector (Fin 6) 32) := by
  simp [firstTable,Vector.map_mk,Displacement.code]

theorem second_codes : secondTable.map Displacement.code =
    (⟨#[0,1,0,0,0,0,0,0,0,0,0,0,3,0,0,0,5,3,0,0,0,4,2,1,1,1,5,5,5,5,5,5],rfl⟩ : Vector (Fin 6) 32) := by
  simp [secondTable,Vector.map_mk,Displacement.code]

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation
