module
public import OpenTuring.Arithmetic.PackedClock
public import OpenTuring.Logic.BinaryHaltingFormula

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Arithmetic.Machine.InternalClock
open OpenTuring.Machine.Packed hiding Configuration
open OpenTuring.Logic.FirstOrder OpenTuring.Logic.FirstOrder.Expanded
open OpenTuring.Logic.FirstOrder.Expanded.OmegaDomain
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SquareRepresentation OpenTuring.Arithmetic.Machine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

variable {format : RowFormat} (machine : Machine format)
variable {V : Type} {E G : V → V → Prop} {base : Prop} [GuardedArithmeticBase E base]
variable {L : GuardedArithmeticModel E G base} {inhabited : Nonempty V} (D : OmegaDomain L inhabited)
local notation "K" => (L.squareContext inhabited)
local notation "W" => D.Points
local instance : (W)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := D.models_peano

private theorem bitFlag (n : Nat) : (Nat.mod n 2 == 1).toNat = Nat.mod n 2 := by
  rcases (show Nat.mod n 2 = 0 ∨ Nat.mod n 2 = 1 from Nat.mod_two_eq_zero_or_one n) with h | h <;> simp [h]

theorem tick_move (s : Configuration D) (q : Fin machine.workingStates) (read : Bool)
    (state : s.state = (q.val : W)) (input : remIn s.right 2 = D.bitValue read) :
    Configuration.decode (D := D) (tick machine s.code) =
      D.moveResult s (Nat.mod (Nat.div (machine.rowCode q read) 2) 2 == 1)
        (Nat.mod (machine.rowCode q read) 2 == 1) (Nat.div (machine.rowCode q read) 4) := by
  classical
  let row := machine.rowCode q read
  have guard : s.state < (machine.workingStates : W) := (D.lt_numeral_iff s.state machine.workingStates).mpr ⟨q.val,q.isLt,state⟩
  have lookup : digit machine.table s.state s.right = (row : W) := by
    rw [state,digit_at_row machine,input]
    cases read
    · simp [bitValue, row, Machine.rowCode]
    · simp [bitValue, row, Machine.rowCode]
  have wb : D.bitValue (Nat.mod (Nat.div row 2) 2 == 1) = Nat.mod (Nat.div row 2) 2 := by
    rw [D.bitValue_cast,bitFlag]
  have parity : remIn (row : W) 2 = 1 ↔ Nat.mod row 2 = 1 := by
    rw [← Nat.cast_two,remIn_cast]
    exact Nat.cast_eq_one
  have twice : (2 : W) * 2 = 4 := by
    exact_mod_cast (show (2 : Nat) * 2 = 4 from rfl)
  have next : divIn (row : W) 4 = Nat.div row 4 := by
    simpa only [Nat.cast_ofNat] using divIn_cast (M := W) row 4
  have write : remIn (divIn (row : W) 2) 2 = D.bitValue (Nat.mod (Nat.div row 2) 2 == 1) := by
    rw [wb]
    have first := divIn_cast (M := W) row 2
    have second := remIn_cast (M := W) (Nat.div row 2) 2
    simpa only [Nat.cast_ofNat] using (congrArg (fun x => remIn x ((2 : Nat) : W)) first).trans second
  have unfoldTick :
      tick machine s.code =
        if remIn (row : W) 2 = 1 then
          Arithmetic.Machine.encode (divIn (row : W) 4) (2*s.left+remIn (divIn (row : W) 2) 2) (divIn s.right 2)
        else
          Arithmetic.Machine.encode (divIn (row : W) 4) (divIn s.left 2)
            (4*divIn s.right 2+2*remIn (divIn (row : W) 2) 2+remIn s.left 2) := by
    simp only [tick,Configuration.code,Arithmetic.Machine.encode,Arithmetic.pi₁_pair,Arithmetic.pi₂_pair,
      guard,↓reduceIte,lookup]
  rw [unfoldTick]
  change _ = D.moveResult s _ (Nat.mod row 2 == 1) _
  simp only [parity,next,write,moveResult,← show row = machine.rowCode q read from rfl,beq_iff_eq]
  split
  · simp only [Configuration.decode,Arithmetic.Machine.encode,Arithmetic.pi₁_pair,Arithmetic.pi₂_pair,add_comm]
  · simp only [Configuration.decode,Arithmetic.Machine.encode,Arithmetic.pi₁_pair,Arithmetic.pi₂_pair]
    rw [mul_add,← mul_assoc,twice]
    rw [add_comm (2 * D.bitValue (Nat.mod (Nat.div row 2) 2 == 1)) (4 * divIn s.right 2)]
    rw [add_comm (4 * divIn s.right 2 + 2 * D.bitValue (Nat.mod (Nat.div row 2) 2 == 1)) (remIn s.left 2)]


/-- Literal packed rows and the symbolic sentence generator describe the
same internal transition. No bound is imposed on the destination label. -/
theorem binaryStep_iff (s t : Internal.Configuration V) :
    BinaryStep E (stateEncoding machine 0).code (symbolicTable machine 0) s t ↔
      ∃ q : Fin machine.workingStates, ∃ read : Bool,
        OpenTuring.SetTheory.Arithmetic.Numeral E q.val s.state ∧
        let row := RowFormat.decode (machine.rowCode q read)
        Internal.Move E read row.write row.right row.next s t := by
  constructor
  · rintro ⟨q,read,action,found,state,moved⟩
    unfold symbolicTable at found
    split at found
    · contradiction
    next row foundRow =>
      unfold Machine.row? at foundRow
      split at foundRow
      next active =>
        cases foundRow
        cases found
        refine ⟨⟨q.val,active⟩,read,state,?_⟩
        cases h : (RowFormat.decode (machine.rowCode ⟨q.val,active⟩ read)).right <;>
          simpa [stateEncoding,h] using moved
      · contradiction
  · rintro ⟨q,read,state,moved⟩
    let label : StateLabel machine 0 := ⟨q.val,working_mem_stateCodes machine q.isLt⟩
    let row := RowFormat.decode (machine.rowCode q read)
    let action : OpenTuring.Machine.Binary.Action (StateLabel machine 0) :=
      ⟨row.write,if row.right then .right else .left,
        ⟨row.next,row_target_mem_stateCodes machine
          (by unfold Machine.row?; rw [dite_eq_left q.isLt] : machine.row? q.val read = some row)⟩⟩
    refine ⟨label,read,action,?_,state,?_⟩
    · have located : machine.row? label.val read = some row := by
        unfold Machine.row?
        rw [dite_eq_left q.isLt]
      unfold symbolicTable
      split
      next nothing =>
        have bad : some row = (none : Option OpenTuring.Machine.Packed.Row) := located.symm.trans nothing
        cases bad
      next actual someRow =>
        have same : actual = row := Option.some.inj (someRow.symm.trans located)
        subst actual
        rfl
    · change Internal.Move E read row.write row.right row.next s t at moved
      cases h : row.right <;> simpa [action,stateEncoding,h] using moved

theorem binaryStep_eval (s t : Configuration D) :
    BinaryStep E (stateEncoding machine 0).code (symbolicTable machine 0) s.raw t.raw ↔
      s.state < (machine.workingStates : W) ∧
        Configuration.decode (D := D) (tick machine s.code) = t := by
  rw [binaryStep_iff]
  constructor
  · rintro ⟨q,read,atQ,edge⟩
    have state : s.state = (q.val : W) := Subtype.ext (D.numeral_value.mp atQ)
    obtain ⟨input,moved⟩ := (D.move_eval _ _ _ _ _ _).mp edge
    refine ⟨(D.lt_numeral_iff s.state _).mpr ⟨q.val,q.isLt,state⟩,?_⟩
    have step := tick_move machine D s q read state input
    simp only [RowFormat.decode,Bool.beq_eq_decide_eq] at step moved
    exact step.trans moved.symm
  · rintro ⟨guard,moved⟩
    obtain ⟨q,hq,state⟩ := (D.lt_numeral_iff _ _).mp guard
    obtain ⟨read,input⟩ := D.bit_read s.right
    let i : Fin machine.workingStates := ⟨q,hq⟩
    refine ⟨i,read,D.numeral_value.mpr (congrArg Subtype.val state),?_⟩
    apply (D.move_eval _ _ _ _ _ _).mpr
    refine ⟨input,?_⟩
    have step := tick_move machine D s i read state input
    simp only [Bool.beq_eq_decide_eq] at step
    exact moved.symm.trans step

theorem binaryStep_raw_eval (s : Configuration D) (t : Internal.Configuration V) :
    BinaryStep E (stateEncoding machine 0).code (symbolicTable machine 0) s.raw t ↔
      s.state < (machine.workingStates : W) ∧
        t = (Configuration.decode (D := D) (tick machine s.code)).raw := by
  constructor
  · intro edge
    obtain ⟨q,read,_,move⟩ := (binaryStep_iff machine s.raw t).mp edge
    obtain ⟨_,shape⟩ := (D.move_raw_eval s t _ _ _ _).mp move
    rw [shape] at edge
    obtain ⟨working,computed⟩ := (binaryStep_eval machine D s _).mp edge
    exact ⟨working,shape.trans (congrArg Configuration.raw computed.symm)⟩
  · rintro ⟨working,rfl⟩
    exact (binaryStep_eval machine D s _).mpr ⟨working,rfl⟩

end OpenTuring.Arithmetic.Machine.InternalClock
