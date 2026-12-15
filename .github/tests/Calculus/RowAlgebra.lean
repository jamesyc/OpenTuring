module
import OTAxiomCheck
import OpenTuring.Calculus.Applicative.FirstOrder.RowReadback

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Syntax
  OpenTuring.Arithmetic.Model.Language OpenTuring.RegisterMachine.Basic
  Foundation.FirstOrder.Tarski.Basic OpenTuring.Calculus.Applicative.FirstOrder.ReadbackModels

open OpenTuring.Calculus.Applicative
open RowAlgebra
variable {A : Type} [Zero A] [One A] {s : Primitive A}
variable {P : A → Prop} {R : A → A → Prop} [OrdinaryRows s P R]

example {f : A} (positive : P f) : Eqn s P R (s.app f 0) (s.app f s.base) :=
  argument_zero positive

example (separated : ¬R 0 1) : Splitting.Proper (positiveRelation (P := P) (R := R)) :=
  proper (s := s) separated

run_cmd OTAxiomCheck.check .exact [] [
  ``OpenTuring.Calculus.Applicative.RowAlgebra.positive_congruence,
  ``OpenTuring.Calculus.Applicative.RowAlgebra.positive_laws,
  ``OpenTuring.Calculus.Applicative.RowAlgebra.proper,
  ``OpenTuring.Calculus.Applicative.RowAlgebra.argument_zero,
  ``OpenTuring.Calculus.Applicative.RowAlgebra.header_congr,
  ``OpenTuring.Calculus.Applicative.RowAlgebra.diagonal_eqn,
  ``OpenTuring.Calculus.Applicative.RowAlgebra.readback_laws]

-- Only the guarded raw diagonal is additional to the ordinary rows.
example (raw : RawDiagonal s P R) :
    FirstOrder.ReadbackLaws (readbackOperations (s := s) (P := P) (R := R))
      (fun x y => R x.val y.val) :=
  readback_laws raw

-- Algebraic readback needs no first-order syntax or arithmetic model.
example {ops : FirstOrder.Operations A} {Q : A → A → Prop}
    (cong : Splitting.Congruence ops.toSignature Q)
    (laws : Splitting.PositiveLaws ops.toSignature Q)
    (extra : FirstOrder.ReadbackLaws ops R) (incl : Splitting.Below R Q) :
    Splitting.Readback.Local (cong.model laws) (cong.inj ops.base) :=
  FirstOrder.Quotient.local_readback (s := ops) cong laws (extra.weaken incl)
