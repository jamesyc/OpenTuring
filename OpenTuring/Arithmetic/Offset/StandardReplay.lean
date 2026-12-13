module
public import OpenTuring.Arithmetic.Offset.StandardRun
public import OpenTuring.Arithmetic.Offset.Window

@[expose] public section
namespace OpenTuring.Arithmetic.Machine.Offset

variable {format : OpenTuring.Machine.Packed.RowFormat}
open OpenTuring.Machine.Offset
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem totalRun_of_run {table : Table format} {n : Nat} {first last : Config}
    (ran : OpenTuring.PartialRun.advance (OpenTuring.Machine.Offset.step table) first n = some last) : totalRun table n first = last := by
  induction n generalizing first with
  | zero => exact Option.some.inj ran
  | succ n ih =>
    cases edge : step table first with
    | none => simp [OpenTuring.PartialRun.advance,edge] at ran
    | some next =>
      simpa [totalRun,totalStep,edge] using ih (show OpenTuring.PartialRun.advance (OpenTuring.Machine.Offset.step table) next n = some last by
        simpa [OpenTuring.PartialRun.advance,edge] using ran)

private theorem checkpoint_eval (table : Table format) (state n : V) :
    (machineBlueprint table).resultDef.val.Evalb ![state,n] ↔ state = atTime table n := by
  have empty : (fun _ : Fin 0 => n) = (![] : Fin 0 → V) := Subsingleton.elim _ _
  simp [(machineConstruction (V := V) table).result_defined_iff,atTime,empty]

/-- Lift a finite run from the blank tape to any arithmetic model. -/
theorem replay_of_run {table : Table format} {n : Nat} {c : Config}
    (ran : OpenTuring.PartialRun.advance (OpenTuring.Machine.Offset.step table) (blank 0) n = some c) :
    atTime table (n : V) = modelConfig c.state (c.left : V) (c.right : V) := by
  let code : Nat := encodeConfig c
  have standard : (machineBlueprint table).resultDef.val.Evalb (![code,n] : Fin 2 → Nat) := by
    apply (checkpoint_eval table code n).mpr
    rw [atTime_nat]
    exact (congrArg encodeConfig (totalRun_of_run ran)).symm
  have lifted := bold_sigma_one_completeness' (M := V)
    (machineBlueprint table).resultDef.sigma_prop standard
  have reads : (machineBlueprint table).resultDef.val.Evalb (![↑code,↑n] : Fin 2 → V) := by
    simpa [numeral_eq_natCast,Function.comp_def,Matrix.comp_vecCons',Matrix.vec_single_eq_const] using lifted
  have value := (checkpoint_eval table _ _).mp reads
  simpa [code,encodeConfig,modelConfig,nat_cast_pair] using value.symm

end OpenTuring.Arithmetic.Machine.Offset
