module
public import OpenTuring.Theory.NF.FiniteAxioms.Core
public import OpenTuring.Theory.NF.FiniteBasis.Comprehension

/-! Pure NF interpretation of the twenty-two core clauses. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms
variable {A : Type u} {s : Signature A}

theorem CoreLaws.nfModel (core : CoreLaws s) : SetModel core.membership :=
  core.finiteBasis.setModel

theorem consistent_nf_of_core (core : CoreLaws s) : Consistent :=
  core.nfModel.consistent

end OpenTuring.Theory.NF.FiniteAxioms
