module
import OpenTuring.RegisterMachine.ModelReachability

set_option warningAsError true in
assert_not_imported OpenTuring.ClassicalProof.Arithmetic.CertificateVerification
  OpenTuring.ClassicalProof.Arithmetic.Internal.ModelBridge

open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model
open OpenTuring.FirstOrder
open OpenTuring.RegisterMachine.ModelReachability

example {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {R P : Nat}
    (program : OpenTuring.RegisterMachine.Program (Fin R) (Fin P)) :
    FiniteDefinable L_arith A (fun arguments : Fin 2 → A => (ArithRMReachesExistsCode A program) (arguments 0) (arguments 1)) :=
  pa_definable2_arithRMReachesExists hPA program
