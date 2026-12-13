module
public import Berkeley_279.Machine.Reflection
public import OpenTuring.Arithmetic.StateMorphism
@[expose] public section
set_option maxRecDepth 4096

namespace Berkeley_279.Machine.Model
open OpenTuring.Machine.Packed OpenTuring.Arithmetic.Machine
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem reflected_rows (q : Fin 282) (b : Bool) :
    RowFormat.decode (mirrorMachine.table.lookup (2*q.val+b.toNat)) =
      let row := RowFormat.decode (prequotientMachine.rowCode q b)
      {row with right := !row.right} := by
  have h := mirror_rows q ⟨b.toNat,by cases b <;> decide⟩
  simp only at h
  rcases Nat.mod_two_eq_zero_or_one (prequotientMachine.table.lookup (2*q.val+b.toNat)) with d | d <;>
    simp [RowFormat.decode,Machine.rowCode,h.1,h.2.1,h.2.2,d]
  all_goals rfl

theorem reflect_tick (code : M) :
    reflectTape (tick mirrorMachine code) = tick prequotientMachine (reflectTape code) := by
  have forward := reflectTape_tick (M := M) (source := prequotientMachine) (target := mirrorMachine)
    rfl reflected_rows (reflectTape code)
  have back := congrArg reflectTape forward
  simpa only [reflectTape_involution] using back.symm

theorem reflected_halts
    (h : (haltsDef mirrorMachine).val.Evalb (![] : Fin 0 → M)) :
    (haltsDef prequotientMachine).val.Evalb (![] : Fin 0 → M) :=
  halts_of_clock_map reflectTape reflectTape_definable reflect_tick reflectTape_zero
    (fun x stopped => by simpa only [reflectTape_state,mirror_working_states,prequotient_working_states]
      using stopped) h

noncomputable def classCode (q : M) : M := finiteLookup 279 quotientClasses.toList q

theorem classCode_cast (q : Nat) : classCode (q : M) = (quotientState q : M) := by
  unfold classCode
  rw [finiteLookup_cast]
  congr 1
  unfold quotientState
  by_cases active : q < 282
  · simp [active]
  · have outside : quotientClasses.size ≤ q := by
      rw [prequotient_binding.2.1]
      omega
    simp [active,Array.getElem?_eq_none outside]

theorem classCode_active (q : M) :
    q < (282 : M) ↔ classCode q < (279 : M) := by
  by_cases active : q < (282 : M)
  · obtain ⟨i,same⟩ := (lt_numeral_iff (n := 282)).mp
      (show q < ORingStructure.numeral 282 by simpa only [numeral_eq_natCast,Nat.cast_ofNat] using active)
    rw [numeral_eq_natCast] at same
    rw [same,classCode_cast]
    have bound := quotient_active_checked i
    constructor
    · intro _; exact_mod_cast bound
    · intro _; exact_mod_cast i.isLt
  · have stop : classCode q = (279 : M) := by
      apply finiteLookup_terminal
      have size : quotientClasses.toList.length = 282 := rfl
      simpa only [size,Nat.cast_ofNat] using le_of_not_gt active
    simp [active,stop]

private theorem quotient_decoded_rows (q : Fin 282) (b : Bool) :
    RowFormat.decode (machine.table.lookup (2*quotientState q.val+b.toNat)) =
      let row := RowFormat.decode (prequotientMachine.rowCode q b)
      {row with next := quotientState row.next} := by
  have h := quotient_rows q ⟨b.toNat,by cases b <;> decide⟩
  simp only at h
  simp [RowFormat.decode,Machine.rowCode,h.1,h.2.1,h.2.2]
  exact ⟨rfl,rfl⟩

theorem quotient_tick (code : M) :
    mapControl classCode (tick prequotientMachine code) = tick machine (mapControl classCode code) :=
  mapControl_tick classCode quotientState classCode_cast classCode_active quotient_decoded_rows code

/-- The 282-state mirrored decoder and the supplied 279-state table agree
on internal halting, including nonstandard run lengths. -/
theorem actual_halts_of_mirror_halts
    (h : (haltsDef mirrorMachine).val.Evalb (![] : Fin 0 → M)) :
    (haltsDef machine).val.Evalb (![] : Fin 0 → M) := by
  have blank : mapControl (M := M) classCode 0 = 0 := by
    have zero : encode (0 : M) 0 0 = 0 := by simp [encode,Arithmetic.pair]
    calc
      mapControl classCode 0 = mapControl classCode (encode 0 0 0) := congrArg _ zero.symm
      _ = encode (classCode (0 : M)) 0 0 := mapControl_encode ..
      _ = 0 := by rw [← Nat.cast_zero (R := M),classCode_cast]; exact zero
  apply halts_of_clock_map (mapControl classCode)
    (mapControl_definable _ (finiteLookup_definable _ _)) quotient_tick blank _ (reflected_halts h)
  intro code stopped
  simpa only [mapControl,encode,Arithmetic.pi₁_pair,working_states,Nat.cast_ofNat] using
    mt (classCode_active (π₁ code)).mpr stopped

end Berkeley_279.Machine.Model
