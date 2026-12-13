module
public import OpenTuring.Calibration.Truth.TruthBinary
public import OpenTuring.Calibration.Truth.TruthBinders
import Mathlib.Tactic.FinCases

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Calibration.CodedGraph

open OpenTuring.Calculus.RelationEquations

open OpenTuring.Logic.FirstOrder OpenTuring.Logic.FirstOrder.Expanded OpenTuring.SquareRepresentation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} {E G : V → V → Prop}
variable {base : Prop} [GuardedArithmeticBase E base]
variable {L : GuardedArithmeticModel E G base} {inhabited : Nonempty V}

set_option maxHeartbeats 150000 in
theorem formulaLayer_formula (laws : GuardedArithmeticModel E G base) (inhabited : Nonempty V) {n w d t u i f e : Nat}
    (hw : w<n) (hd : d<n) (ht : t<n) (hu : u<n) (hi : i<n) (hf : f<n) (he : e<n) :
    (laws.squareContext inhabited).square.Definable n
      (fun v => FormulaLayer (laws.squareContext inhabited) ⟨v w,v d,v t,v u⟩ (v i) (v f) (v e)) := by
  let N := (laws.squareContext inhabited)
  have truth := arithmeticOn_definable (E := E) (G := G) truthInputDef.val hw
    (arg := ![i]) (by intro j; fin_cases j; exact hi)

  have atom := atomLayer_formula laws inhabited hw ht hu hi he
  have binary := binaryLayer_formula laws inhabited hw hi hf he
  have binder := binderLayer_formula laws inhabited hw hd hi hf he
  have top : N.square.Definable n (fun v => arith (E := E) (G := G) truthInputDef.val (v w) ![v i]) :=
    truth.congr (fun v => by
      have args : (fun j => v ((![i] : Fin 1 → Nat) j)) = ![v i] := by
        funext j
        have eq : j=0 := Subsingleton.elim _ _
        subst j
        rfl
      rw [args])
  exact top.or ((atom false).or ((atom true).or ((binary true).or ((binary false).or ((binder true).or (binder false))))))


end OpenTuring.Calibration.CodedGraph
