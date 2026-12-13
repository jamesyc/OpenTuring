module
public import OpenTuring.Arithmetic.ClockMorphism
public import OpenTuring.Machine.Tape.Arithmetic
@[expose] public section

namespace OpenTuring.Arithmetic.Machine
open OpenTuring.Machine.Packed
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem encode_row_parts (n : Nat) : RowFormat.encode (RowFormat.decode n) = n := by
  rcases Nat.mod_two_eq_zero_or_one n with dir | dir <;>
    rcases Nat.mod_two_eq_zero_or_one (n / 2) with write | write <;>
    simp [RowFormat.encode,RowFormat.decode,dir,write] <;> omega

theorem tick_row {format : RowFormat} (machine : Machine format) (q : Fin machine.workingStates) (read : Bool)
    (l r : M) :
    let row := RowFormat.decode (machine.rowCode q read)
    tick machine (encode (q.val : M) l (pushBit read r)) =
      if row.right then encode (row.next : M) (pushBit row.write l) r
      else fromLeft row.next l (pushBit row.write r) :=
  Reaches.tick_of_row q.isLt (encode_row_parts _).symm l r

noncomputable def reflectTape (code : M) : M :=
  encode (π₁ code) (divIn (π₂ (π₂ code)) 2)
    (2*π₁ (π₂ code)+remIn (π₂ (π₂ code)) 2)

@[definability] theorem reflectTape_definable : 𝚺ᴬ₁-Function₁ (reflectTape (M := M)) := by
  unfold reflectTape encode divIn remIn
  definability

@[simp] theorem reflectTape_encode_push (q l r : M) (b : Bool) :
    reflectTape (encode q l (pushBit b r)) = encode q r (pushBit b l) := by
  simp only [reflectTape,encode,Arithmetic.pi₁_pair,Arithmetic.pi₂_pair,pushBit_div,pushBit_rem]
  rfl

@[simp] theorem reflectTape_fromLeft (q : Nat) (l r : M) :
    reflectTape (fromLeft q l r) = encode (q : M) r l := by
  obtain ⟨b,parts⟩ := pushBit_split l
  rw [← parts,fromLeft_pushBit,reflectTape_encode_push]

@[simp] theorem reflectTape_zero : reflectTape (0 : M) = 0 := by
  have zero : encode (0 : M) 0 (pushBit false 0) = 0 := by simp [encode,Arithmetic.pair]
  exact (congrArg reflectTape zero.symm).trans ((reflectTape_encode_push 0 0 0 false).trans zero)

@[simp] theorem reflectTape_state (code : M) : π₁ (reflectTape code) = π₁ code := by
  simp [reflectTape,encode]

@[simp] theorem reflectTape_involution (code : M) : reflectTape (reflectTape code) = code := by
  obtain ⟨b,parts⟩ := pushBit_split (π₂ (π₂ code))
  have input : code = encode (π₁ code) (π₁ (π₂ code)) (pushBit b (divIn (π₂ (π₂ code)) 2)) := by
    simp [encode,parts]
  conv_lhs => rw [input,reflectTape_encode_push,reflectTape_encode_push]
  exact input.symm

/-- Rowwise tape reflection extends uniformly to nonstandard clock indices. -/
theorem reflectTape_tick {sourceFormat targetFormat : RowFormat}
    {source : Machine sourceFormat} {target : Machine targetFormat}
    (sameSize : source.workingStates = target.workingStates)
    (rows : ∀ (q : Fin source.workingStates) (b : Bool),
      RowFormat.decode (target.table.lookup (2*q.val+b.toNat)) =
        let row := RowFormat.decode (source.rowCode q b)
        {row with right := !row.right}) (code : M) :
    reflectTape (tick source code) = tick target (reflectTape code) := by
  by_cases active : π₁ code < (source.workingStates : M)
  · obtain ⟨q,state⟩ := (lt_numeral_iff (n := source.workingStates)).mp
      (show π₁ code < ORingStructure.numeral source.workingStates by
        simpa only [numeral_eq_natCast] using active)
    rw [numeral_eq_natCast] at state
    obtain ⟨b,parts⟩ := pushBit_split (π₂ (π₂ code))
    let l := π₁ (π₂ code)
    let r := divIn (π₂ (π₂ code)) 2
    have input : code = encode (q.val : M) l (pushBit b r) := by
      simp [l,r,encode,parts,← state]
    let row := RowFormat.decode (source.rowCode q b)
    rw [input,reflectTape_encode_push,tick_row source q b]
    rw [tick_row target ⟨q.val,by simpa only [← sameSize] using q.isLt⟩ b]
    have rowEq := rows q b
    change RowFormat.decode (target.table.lookup (2*q.val+b.toNat)) =
      {row with right := !row.right} at rowEq
    simp only [Machine.rowCode,rowEq]
    change reflectTape (if row.right then _ else _) = if !row.right then _ else _
    cases dir : row.right
    · simp only [Bool.false_eq_true,↓reduceIte,Bool.not_false,reflectTape_fromLeft]
      rfl
    · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
      obtain ⟨a,left⟩ := pushBit_split r
      rw [← left,reflectTape_encode_push,fromLeft_pushBit]
      rfl
  · have reflectedInactive : ¬π₁ (reflectTape code) < (target.workingStates : M) := by
      simpa only [reflectTape_state,← sameSize] using active
    simp only [tick,active,reflectedInactive,↓reduceIte]

end OpenTuring.Arithmetic.Machine
