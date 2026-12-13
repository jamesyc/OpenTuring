module
public import OpenTuring.Logic.Membership.Equality

/-! Individual membership-language axioms and schema constructors. Named
set theories choose which of these sentences and schemas to include. -/
@[expose] public section

namespace OpenTuring.SetTheory.Axioms
open OpenTuring.Logic.Membership

/-- Extensionality. -/
def fixedExt : Formula := (.all (.all (.imp (.all (.imp (.mem 0 2) (.mem 0 1))) (.imp (.all (.imp (.mem 0 1) (.mem 0 2))) (.eq 1 0)))))

/-- Empty set. -/
def fixedEmpty : Formula := (.ex (.all (.imp (.mem 0 1) (.bot))))

/-- Pairing. -/
def fixedPair : Formula := (.all (.all (.ex (.all (.and (.imp (.mem 0 1) (.or (.eq 0 3) (.eq 0 2))) (.imp (.or (.eq 0 3) (.eq 0 2)) (.mem 0 1)))))))

/-- Union. -/
def fixedUnion : Formula := (.all (.ex (.all (.and (.imp (.mem 0 1) (.ex (.and (.mem 0 3) (.mem 1 0)))) (.imp (.ex (.and (.mem 0 3) (.mem 1 0))) (.mem 0 1))))))

/-- Power set. -/
def fixedPower : Formula := (.all (.ex (.all (.and (.imp (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 3)))) (.imp (.all (.imp (.mem 0 1) (.mem 0 3))) (.mem 0 1))))))

/-- Existence of the least inductive set. -/
def fixedOmega : Formula := (.ex (.and (.and (.ex (.and (.all (.imp (.mem 0 1) (.bot))) (.mem 0 1))) (.all (.imp (.mem 0 1) (.ex (.and (.all (.and (.imp (.mem 0 1) (.or (.mem 0 2) (.eq 0 2))) (.imp (.or (.mem 0 2) (.eq 0 2)) (.mem 0 1)))) (.mem 0 2)))))) (.all (.imp (.and (.ex (.and (.all (.imp (.mem 0 1) (.bot))) (.mem 0 1))) (.all (.imp (.mem 0 1) (.ex (.and (.all (.and (.imp (.mem 0 1) (.or (.mem 0 2) (.eq 0 2))) (.imp (.or (.mem 0 2) (.eq 0 2)) (.mem 0 1)))) (.mem 0 2)))))) (.all (.imp (.mem 0 2) (.mem 0 1)))))))

/-- Foundation. -/
def fixedFoundation : Formula := (.all (.imp (.ex (.mem 0 1)) (.ex (.and (.mem 0 1) (.all (.imp (.mem 0 1) (.imp (.mem 0 2) (.bot))))))))


/-- For each set, a subset contains exactly those members satisfying the body. -/
def separationFormula (body : Formula) := Formula.all (.ex (.all
 (sourceIff (.mem 0 1) (.and (.mem 0 2) body))))
/-- There is exactly one output for each input in the domain set. -/
def functionalityFormula (a b : Formula) := Formula.all (.all (.all
 (.imp a (.imp b (.eq 1 0)))))
/-- A functional property on a set has a set of output values. -/
def replacementFormula (a b c : Formula) := Formula.imp (functionalityFormula a b)
 (.all (.ex (.all (sourceIff (.mem 0 1) (.ex (.and (.mem 0 3) c))))))
/-- Put the separation element in the innermost slot and shift parameters past the set variables. -/
def sepIndex (i : Nat) := if i=0 then 0 else i+2
/-- Place the replacement input and output under the existence binders. -/
def repAIndex (i : Nat) := if i=0 then 2 else if i=1 then 1 else i+1
/-- Place the replacement input and output under the uniqueness binders. -/
def repBIndex (i : Nat) := if i=0 then 2 else if i=1 then 0 else i+1
/-- Place the replacement input and output under the image-set binders. -/
def repCIndex (i : Nat) := if i=0 then 0 else if i=1 then 1 else i+2

/-- Close the separation instance over all of its parameters. -/
def separationSchema (n : Nat) (phi : Formula) := allPrefix n (separationFormula (rename sepIndex phi))
/-- Close the replacement instance over all of its parameters. -/
def replacementSchema (n : Nat) (phi : Formula) := allPrefix n
 (replacementFormula (rename repAIndex phi) (rename repBIndex phi) (rename repCIndex phi))


end OpenTuring.SetTheory.Axioms
