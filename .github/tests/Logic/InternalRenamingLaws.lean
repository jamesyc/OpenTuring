module

import OpenTuring.ClassicalProof.Arithmetic.Internal.RenamingLaws

set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.ORear.Internal.StagesAndHull
  OpenTuring.Theory.ZF.ORear.Internal.InternalReplacement

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Internal

variable {M : Type} [PAStructure M] [PAModel M]

example {r q c : PAM M}
    (agree : ∀ v : PAM M, fListHasA v c ≠ 0 → rEval r v = rEval q v) :
    fListRenameA r c = fListRenameA q c :=
  fListRenameA_congr agree

example {r q t φ : PAM M}
    (compose : ∀ v : PAM M, usesVarA v φ ≠ 0 → rEval q (rEval r v) = rEval t v) :
    renameA q (renameA r φ) = renameA t φ :=
  renameA_comp compose
