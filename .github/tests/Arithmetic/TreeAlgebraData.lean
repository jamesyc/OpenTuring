module
import OpenTuring.ClassicalProof.Arithmetic.TreeAlgebra

set_option warningAsError true in
assert_not_imported OpenTuring.ClassicalProof.Arithmetic.Models
  OpenTuring.ClassicalProof.Arithmetic.Internal.TreeRecursion
  OpenTuring.Arithmetic.Model.PA.Algebra

open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.PAM
universe u
variable {M : Type u} [PAStructure M]

-- Shape and local relational laws are usable without a PAModel instance.
example (S : TreeAlgebra M) {L K : PAM M → PAM M → PAM M → Prop} {c a r : PAM M}
    (lookup : ∀ child arg res, child < c → L child arg res → K child arg res)
    (step : S.Step L c a r) : S.Step K c a r := S.monotone lookup step

example (S : TreeAlgebra M) {L K : PAM M → PAM M → PAM M → Prop} {c a x y : PAM M}
    (lookup : ∀ child arg x y, child < c → L child arg x → K child arg y → x = y)
    (left : S.Step L c a x) (right : S.Step K c a y) : x = y :=
  S.deterministic lookup left right
