module
import OpenTuring.ClassicalProof.Arithmetic.Internal.TreeRecursion.Algebra

set_option warningAsError true in
assert_not_imported OpenTuring.ClassicalProof.Arithmetic.Internal.Syntax
  OpenTuring.Calculus.CGB2.BeforeAX.Internal.Compiler

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.ClassicalProof.Arithmetic.Internal

-- The recursion layer accepts arbitrary definable node shapes and operations.
example {M : Type} [PAStructure M] [PAModel M] (S : TreeAlgebra M)
    {c : PAM M} (arg : PAM M) (shape : S.isUnary c) :
    S.toSpec.eval c arg = S.unary c arg
      (S.toSpec.eval (S.right c) (S.childArg c arg (S.right c))) :=
  S.eval_unary arg shape

example {M : Type} [PAStructure M] [PAModel M] (S : TreeAlgebra M)
    {k : Nat} {node arg : (Fin k → PAM M) → PAM M}
    (hn : PAFunN k node) (ha : PAFunN k arg) :
    PAFunN k (fun xs => S.toSpec.eval (node xs) (arg xs)) :=
  S.toSpec.paFun_app hn ha
