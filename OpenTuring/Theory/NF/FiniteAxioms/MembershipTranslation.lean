module
public import OpenTuring.Theory.NF.FiniteAxioms.Syntax
public import OpenTuring.Logic.Membership.PredicateEmbedding

/-! The membership-language reading in the finite presentation's two native
predicates. This syntax layer is independent of quotient-model semantics
and does not import the Cantorian-set axiom or its NF extension. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms

def translate (p : OpenTuring.Logic.Membership.Sentence) : FFL.FirstOrder.Sentence language :=
  OpenTuring.Logic.Membership.PredicateEmbedding.sentence RelationSymbol.equal RelationSymbol.member p

end OpenTuring.Theory.NF.FiniteAxioms
