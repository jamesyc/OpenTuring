module
public import OpenTuring.Theory.NF.FiniteAxioms.Cantorian
public import OpenTuring.Theory.NF.FiniteAxioms.CoreInterpretation
public import OpenTuring.Theory.NF.CantorianSets

/-! The concrete finite theory interprets pure NF and, with its separate
eighteen-clause extension, full NF+CS. The comprehension witness construction
is structural in a finite stratification certificate. This semantic theorem
does not by itself claim an arithmetic proof-code compiler. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms
variable {A : Type u} {s : Signature A}

theorem CantorianLaws.nfCSModel (cs : CantorianLaws s) (core : CoreLaws s) :
    CSModel core.membership :=
  ⟨core.nfModel,cs.cantorianAxiom core⟩

theorem consistent_nfCS_of_forty (core : CoreLaws s) (cs : CantorianLaws s) :
    OpenTuring.Logic.Membership.Theory.Consistent withCS :=
  (cs.nfCSModel core).consistent

end OpenTuring.Theory.NF.FiniteAxioms
