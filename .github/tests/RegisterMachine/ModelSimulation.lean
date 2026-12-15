module
import OpenTuring.RegisterMachine.ModelSimulation
import OpenTuring.RegisterMachine.Tape.UnaryLocalNative

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.ZF.Axioms
  OpenTuring.RegisterMachine.Tape.UnaryDecoderArithmetic OpenTuring.RegisterMachine.Tape.UnaryDecoder

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.RegisterMachine OpenTuring.RegisterMachine.ModelSimulation
open OpenTuring.Machine.Binary.Terminal

example {A : Type} [L_arith.Structure A] (model : A ⊨ PA) {R P N : Nat}
    {program : Program (Fin R) (Fin P)} {machine : TM N}
    {frame : ArithRMState A R P → A → Prop}
    (simulation : SegmentSimulation program machine frame)
    {state : ArithRMState A R P} {code : A} (represented : frame state code) :
    ArithHaltsFrom A machine code ↔ ArithRMHalts A program state :=
  simulation.halts_iff model represented

example {A : Type} [L_arith.Structure A] (model : A ⊨ PA) {N R : Nat}
    (machine : TM N) (hardware : UnaryProtocol.Hardware N R)
    (checked : hardware.CoreChecked machine.trans Transition.go)
    (before after : List A) (value right : A) :
    ArithReach A machine
      (UnaryDecoder.LocalArithmetic.selectedCode hardware.copy0 before value after right)
      (UnaryDecoder.LocalArithmetic.successCode hardware.readSuccess
        (before ++ succA A value :: after) right) :=
  UnaryDecoder.LocalArithmetic.increment model machine hardware checked before after value right
