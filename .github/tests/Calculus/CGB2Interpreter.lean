module
import OpenTuring.Calculus.CGB2.Interpreter

set_option warningAsError true in
assert_not_imported OpenTuring.Calculus.CGB2.Native OpenTuring.Arithmetic.Model.PA.Coding
  OpenTuring.ClassicalProof.Arithmetic.CertificateVerification

open OpenTuring.Calculus.CGB2

universe u
variable {Value : Type u}

example (ops : Operations Value) (m : Memory Value) : prepare ops ⟨[]⟩ m = m := rfl

-- Any carrier and interpretation can execute commands without a theory instance.
example (ops : Operations Value) (axioms : AxiomPrefix Value) (a x y : Value) (m : Memory Value) :
    stepCommand ops axioms (.ax a x y) m =
      stepCommand ops ⟨[]⟩ (.ax a x y) (prepare ops axioms m) :=
  stepCommand_ax_prepare ops axioms a x y m
