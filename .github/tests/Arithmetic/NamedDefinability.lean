module
import OpenTuring.ClassicalProof.Arithmetic.Definability

set_option warningAsError true in
assert_not_imported OpenTuring.ClassicalProof.Arithmetic.Models
  OpenTuring.ClassicalProof.Arithmetic.Internal.TreeRecursion
  OpenTuring.Arithmetic.Model.PA.Algebra

open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.PAM
universe u
variable {M : Type u} [PAStructure M]

-- Both arities and the carrier universe vary, with no arithmetic laws or induction.
example {n m : Nat} {f : (Fin m → PAM M) → PAM M} (defined : PAFunN m f)
    {gs : Fin m → (Fin n → PAM M) → PAM M} (args : ∀ i, PAFunN n (gs i)) :
    PAFunN n (fun xs => f (fun i => gs i xs)) := paFun_app defined args

-- Repeated target arguments require no injectivity premise.
example {P : (Fin 5 → PAM M) → Prop} (defined : PADefN 5 P) :
    PADefN 2 (fun xs => P (fun _ => xs 0)) := paDef_reindex defined (fun _ => 0)

-- Zero target arguments also work for formulas without free inputs.
example (c : PAM M) : PAFunN 0 (fun _ => c) := paFun_const c
