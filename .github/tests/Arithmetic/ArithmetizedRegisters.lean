module
import OpenTuring.ClassicalProof.Arithmetic.Internal.ModelBridge
import OpenTuring.RegisterMachine.Basic

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.ORear.Internal.Refutation

open FirstOrder OpenTuring.ClassicalProof.Arithmetic OpenTuring.Arithmetic.Model

example (r : Fin 2) (z n : Fin 3) :
    (.decNZ r z n : OpenTuring.RegisterMachine.Instruction (Fin 2) (Fin 3)) = OpenTuring.RegisterMachine.Instruction.decNZ r z n := rfl

example (program : OpenTuring.RegisterMachine.Program (Fin 2) (Fin 3)) : OpenTuring.RegisterMachine.Program (Fin 2) (Fin 3) := program

example {M : Type} [PAStructure M] [PAModel M] : PAM M ⊨ PA :=
  OpenTuring.ClassicalProof.Arithmetic.Internal.pam_models_PA
