module
public import OpenTuring.Arithmetic.PackedStep
public import OpenTuring.Arithmetic.PackedColumns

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

def terminalAt : ArithmeticSemisentence 1 :=
  let limit := machine.workingStates
  “i. ∃ q l r, !((clockCoordinates machine)) i q l r ∧ ¬q < ↑limit”

theorem terminalAt_eval (i : W) :
    (terminalAt machine).Evalb ![i] ↔ ¬(clockAt machine D i).state < (machine.workingStates : W) := by
  have readings : (terminalAt machine).Evalb ![i] ↔
      ∃ q l r : W, clock machine i 0 = Arithmetic.Machine.encode q l r ∧ ¬q < (machine.workingStates : W) := by
    simp [terminalAt,clockCoordinates_eval,Semiformula.eval_rew,Function.comp_def,Matrix.comp_vecCons',
      Empty.eq_elim,Matrix.empty_eq,Matrix.constant_eq_singleton,numeral_eq_natCast,
      -not_lt,-exists_and_left,-exists_and_right]
  rw [readings]
  constructor
  · rintro ⟨q,l,r,eq,terminal⟩
    simpa [clockAt,Configuration.decode,eq,Arithmetic.Machine.encode] using terminal
  · intro terminal
    let c := clockAt machine D i
    exact ⟨c.state,c.left,c.right,(Configuration.encode_decode _).symm,terminal⟩

theorem terminal_class :
    Binary E G (fun x (_ : V) => ∃ h : E x D.omega, ¬(clockAt machine D ⟨x,h⟩).state < (machine.workingStates : W)) :=
  D.unary_arithmetic_class (terminalAt machine)
    (fun i => ¬(clockAt machine D i).state < (machine.workingStates : W)) (terminalAt_eval machine D)

theorem first_clock_halt {witness : W} (hwitness : ¬(clockAt machine D witness).state < (machine.workingStates : W)) :
    ∃ first : W, ¬(clockAt machine D first).state < (machine.workingStates : W) ∧
      ∀ i : W, i < first → (clockAt machine D i).state < (machine.workingStates : W) := by
  let halted := fun x (_ : V) => ∃ h : E x D.omega, ¬(clockAt machine D ⟨x,h⟩).state < (machine.workingStates : W)
  obtain ⟨cut,spec⟩ := L.schemas.separation halted (terminal_class machine D) D.omega D.omega
  have sub : OpenTuring.SetTheory.Membership.Subset (K).mem cut D.omega := fun x hx => ((spec x).mp hx).1
  have someTerminal : OpenTuring.SetTheory.Membership.NonemptySet (K).mem cut :=
    ⟨witness.val,(spec _).mpr ⟨witness.property,witness.property,hwitness⟩⟩
  obtain ⟨first,inside,least⟩ := ((K).omega_ordinal D.specification).ordered.least cut sub someTerminal
  obtain ⟨_,typed,stop⟩ := (spec first).mp inside
  refine ⟨⟨first,typed⟩,stop,fun i before => Classical.byContradiction fun nonworking => ?_⟩
  have inCut := (spec i.val).mpr ⟨i.property,i.property,nonworking⟩
  rcases least i.val inCut with eq | after
  · have same : (⟨first,typed⟩ : W) = i := Subtype.ext eq
    exact D.lt_irrefl i (same ▸ before)
  · exact D.lt_irrefl i (D.lt_trans before after)

/-- A first terminal state has an actual label in the finite symbolic table:
it is the start label or the target of its immediately preceding row. -/
theorem first_clock_label {first : W}
    (earlier : ∀ i : W, i < first → (clockAt machine D i).state < (machine.workingStates : W)) :
    ∃ label : StateLabel machine 0, (clockAt machine D first).state = (label.val : W) := by
  rcases D.nat_predecessor first with rfl | ⟨i,rfl⟩
  · exact ⟨startLabel machine 0,by rw [clockAt_zero]; rfl⟩
  have working := earlier i (D.lt_succ_self i)
  obtain ⟨q,hq,state⟩ := (D.lt_numeral_iff _ _).mp working
  obtain ⟨read,input⟩ := D.bit_read (clockAt machine D i).right
  let qi : Fin machine.workingStates := ⟨q,hq⟩
  let row := RowFormat.decode (machine.rowCode qi read)
  have found : machine.row? q read = some row := by
    unfold Machine.row?
    rw [dite_eq_left hq]
  refine ⟨⟨row.next,row_target_mem_stateCodes machine found⟩,?_⟩
  have next := (clockAt_succ machine D i).trans (tick_move machine D (clockAt machine D i) qi read state input)
  rw [next]
  unfold moveResult
  split <;> rfl

end OpenTuring.Arithmetic.Machine.InternalClock
