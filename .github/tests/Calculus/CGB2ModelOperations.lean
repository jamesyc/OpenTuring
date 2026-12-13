module
import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Arithmetic

set_option warningAsError true in
assert_not_imported OpenTuring.ClassicalProof.Arithmetic.CertificateVerification
  OpenTuring.Calculus.CGB2.BeforeAX.Internal.Compiler OpenTuring.Calculus.CGB2.Proof.Elimination

open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model
open OpenTuring.Calculus.CGB2

universe u
noncomputable example {A : Type u} [L_arith.Structure A] (axioms : AxiomPrefix A)
    (state : EnumeratorState A) : Option (EnumeratorState A) :=
  stepEnumerator (arithmeticOperations A) axioms state
