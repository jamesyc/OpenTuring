module
import OpenTuring.Theory.ZF.ORear.SetPredicate.DerivedRules
import OpenTuring.Theory.ZF.ORear.Internal.Interpretation

/-! The named and arithmetic presentations retain the previous constructor
trees and variable slots by definitional equality. -/
set_option warningAsError true
open OpenTuring.ClassicalProof.Named
open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.Theory.ZF.ORear
open OpenTuring.Theory.ZF.ORear.Internal

section
variable (e a b w x p y : Nat)

example : foEmpty e = .all (e + 1) (.not (.mem (e + 1) e)) := rfl
example : foSubM a b = (let z := max a b + 1; .all z (.imp (.mem z a) (.mem z b))) := rfl
example : foSingM w x = (let z := max w x + 1; .all z (.iff (.mem z w) (.eq z x))) := rfl
example : foPairM p x y = (let z := max p (max x y) + 1
  .all z (.iff (.mem z p) (.or (.eq z x) (.eq z y)))) := rfl
example : foKPairM p x y = (let a := max p (max x y) + 1; let b := a + 1
  .ex a (.ex b (.and (foSingM a x) (.and (foPairM b x y) (foPairM p a b))))) := rfl
example : foMemS x y = (let w := max x y + 1; .ex w (.and (foSingM w x) (.mem w y))) := rfl

end

section
variable {M : Type} [PAStructure M] [PAModel M]
variable (e a b w x p y : PAM M)

example : foEmptyA e = fAllA (e + 1) (fNegA (fMemA (e + 1) e)) := rfl
example : foSubMA a b = (let z := max a b + 1; fAllA z (fImpA (fMemA z a) (fMemA z b))) := rfl
example : foSingMA w x = (let z := max w x + 1; fAllA z (fIffA (fMemA z w) (fEqA z x))) := rfl
example : foPairMA p x y = (let z := max p (max x y) + 1
  fAllA z (fIffA (fMemA z p) (fOrA (fEqA z x) (fEqA z y)))) := rfl
example : foKPairMA p x y = (let a := max p (max x y) + 1; let b := a + 1
  fExA a (fExA b (fAndA (foSingMA a x) (fAndA (foPairMA b x y) (foPairMA p a b))))) := rfl
example : foMemSA x y = (let w := max x y + 1; fExA w (fAndA (foSingMA w x) (fMemA w y))) := rfl

end
