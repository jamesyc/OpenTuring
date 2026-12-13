module
public import OpenTuring.Arithmetic.PackedHistory
public import OpenTuring.Arithmetic.PackedTerminal

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Arithmetic.Machine.InternalClock
open OpenTuring.Machine.Packed hiding Configuration
open OpenTuring.Logic.FirstOrder OpenTuring.Logic.FirstOrder.Expanded
open OpenTuring.SetTheory.Arithmetic (At FunctionOn Succ)
open OpenTuring.SetTheory.Arithmetic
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

/-- Construct the three actual history graphs from a terminal internal
clock computation. The first terminal label is read from the finite table. -/
theorem history_of_clock_halts {time : W}
    (h : ¬(clockAt machine D time).state < (machine.workingStates : W)) :
    PackedHistory machine (E := E) := by
  obtain ⟨n,stop,earlier⟩ := first_clock_halt machine D h
  obtain ⟨label,state⟩ := first_clock_label machine D earlier
  obtain ⟨qs,fq,qAt⟩ := clock_component_graph machine D 0 n
  obtain ⟨ls,fl,lAt⟩ := clock_component_graph machine D 1 n
  obtain ⟨rs,fr,rAt⟩ := clock_component_graph machine D 2 n
  change ∀ i : W, E i.val ((K).succ n.val) → At E qs i.val (clockAt machine D i).state.val at qAt
  change ∀ i : W, E i.val ((K).succ n.val) → At E ls i.val (clockAt machine D i).left.val at lAt
  change ∀ i : W, E i.val ((K).succ n.val) → At E rs i.val (clockAt machine D i).right.val at rAt
  have zeroIn : E (0 : W).val ((K).succ n.val) :=
    ((K).mem_succ _ _).mpr ((D.zero_le n).imp_right (congrArg Subtype.val))
  have lastIn : E n.val ((K).succ n.val) := ((K).mem_succ _ _).mpr (Or.inr rfl)
  let first := clockAt machine D 0
  let last := clockAt machine D n
  have missing : symbolicTable machine 0 label false = none :=
    (symbolicTable_none_iff machine 0 label false).mpr fun active =>
      stop ((D.lt_numeral_iff _ _).mpr ⟨label.val,active,state⟩)
  obtain ⟨read,input⟩ := D.bit_read last.right
  have terminal : MissingBinaryRow E (stateEncoding machine 0).code (symbolicTable machine 0) last.raw := by
    refine ⟨label,read,(divIn last.right 2).val,
      (symbolicTable_none_iff machine 0 label read).mpr
        ((symbolicTable_none_iff machine 0 label false).mp missing),
      D.numeral_value.mpr (congrArg Subtype.val state),?_⟩
    exact (D.bitCons_eval _ _ _).mpr ((D.quotient_remainder last.right).trans (by rw [input]))
  refine ⟨n.val,(K).succ n.val,(0 : W).val,qs,ls,rs,D.nat_object n,(K).mem_succ _,
    (K).empty_mem,fq,fl,fr,?_,?_,
    ⟨last.state.val,last.left.val,last.right.val,qAt n lastIn,lAt n lastIn,rAt n lastIn,terminal⟩⟩
  · refine ⟨first.state.val,first.left.val,first.right.val,qAt 0 zeroIn,lAt 0 zeroIn,rAt 0 zeroIn,?_⟩
    change BlankStart E 0 (0 : W).val (clockAt machine D 0).raw
    rw [clockAt_zero]
    exact ⟨rfl,rfl,rfl⟩
  · intro i hi
    have startIn : E i ((K).succ n.val) := ((K).mem_succ _ _).mpr (Or.inl hi)
    have typed := D.member_of_time_domain n i startIn
    let source : W := ⟨i,typed⟩
    let target := D.successor source
    have targetIn : E target.val ((K).succ n.val) := (D.successor_in_domain typed).mpr hi
    let before := clockAt machine D source
    let after := clockAt machine D target
    exact ⟨target.val,(K).mem_succ _,before.state.val,before.left.val,before.right.val,
      after.state.val,after.left.val,after.right.val,qAt source startIn,lAt source startIn,
      rAt source startIn,qAt target targetIn,lAt target targetIn,rAt target targetIn,
      (binaryStep_eval machine D _ _).mpr ⟨earlier source hi,(clockAt_succ machine D source).symm⟩⟩

theorem history_iff_arithmetic :
    PackedHistory machine (E := E) ↔ (haltsDef machine).val.Evalb (![] : Fin 0 → W) := by
  rw [haltsDef_eval]
  exact ⟨clock_halts_of_history machine D,
    fun ⟨time,h⟩ => history_of_clock_halts machine D (time := time) h⟩

end OpenTuring.Arithmetic.Machine.InternalClock
