module
import OpenTuring.Compiler.Forward
import OpenTuring.Compiler.Commands
import OpenTuring.Compiler.Factorization

set_option warningAsError true in
assert_not_imported OpenTuring.Machine.Tape.Encoding OpenTuring.Search.Arithmetic.ModelTree

open OpenTuring OpenTuring.Compiler

universe u v
variable {Value : Type v} {Register : Type u} [DecidableEq Register]
variable [OfNat Value 0] [OfNat Value 1] [Add Value] [Sub Value] [DecidableEq Value]

example (r : Register) (s : Store Value Register) :
    Executes (Source.inc r) s .normal (s.set r (s r + 1)) :=
  Source.run_inc r s

example {p : Program Register} {s t : Store Value Register} {out : Flow}
    (execution : Executes p s out t) : LeavesAt p (atPath [] s) [] out t :=
  execution.realizes [] rfl

variable [LE Register] [DecidableLE Register]

example (p : Program Register) : Equivalent Value p (normalize p) :=
  normalize_sound (executionNormalizationLaws Value) p

example {p q : Program Register} (same : normalize p = normalize q) :
    Equivalent Value p q := equivalent_of_normalized same

-- A terminating compiled execution retains its final store in the contract.
example {p : Program Register} {s t : Store Value Register}
    (execution : Executes p s .halt t) :
    OpenTuring.PartialRun.HaltsWith (step p) (atPath [] s) (fun terminal => terminal.registers = t) :=
  execution.realizes [] rfl
