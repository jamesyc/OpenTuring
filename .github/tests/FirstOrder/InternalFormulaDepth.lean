module
import OpenTuring.ClassicalProof.Arithmetic.Internal.Hilbert
import OpenTuring.Theory.ZF.ORear.Internal.QuantifierRules

/-! Both proof compilers expose the same depth relation and evaluator. -/
set_option warningAsError true

open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Theory.ZF.ORear.Internal

section
variable {M : Type u} [PAStructure M] [PAModel M]

example : cFormDepthSpec M = FormulaDepth.spec M := rfl

example (x y p : PAM M) : cFormDepthA (substA x y p) = cFormDepthA p :=
  cFormDepthA_substA x y p

end

section
variable {M : Type} [PAStructure M] [PAModel M]

example (L : PAM M → PAM M → PAM M → Prop) (c arg res : PAM M) :
    cFormDepthStep L c arg res = fDepthStep L c arg res := rfl

example : cFormDepthSpec M = fDepthSpec M := rfl

example (x p q : PAM M) :
    fDepthA (fAllA x (fImpA p q)) = max (cFormDepthA p) (cFormDepthA q) + 1 + 1 :=
  (fDepthA_all x (fImpA p q)).trans (congrArg (· + 1) (fDepthA_imp p q))

example (x y p : PAM M) : fDepthA (substA x y p) = fDepthA p :=
  fDepthA_substA x y p

end

#print axioms OpenTuring.ClassicalProof.Arithmetic.Internal.FormulaDepth.eval_substA
#print axioms OpenTuring.ClassicalProof.Arithmetic.Internal.cFormDepthA_substA
#print axioms OpenTuring.Theory.ZF.ORear.Internal.fDepthA_substA
