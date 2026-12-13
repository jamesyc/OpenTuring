module
public import Berkeley_279.Theory.Axiom
public import OpenTuring.Theory.Berkeley.AxiomSemantics
@[expose] public section

namespace Berkeley_279.Theory
export OpenTuring.Theory.Berkeley
  (IsBijection IsInitialOrdinal IsCriticalPoint IsBerkeley HasMovingSet IsBerkeley.hasMovingSet
   holds_bijection holds_initialOrdinal holds_criticalPoint holds_berkeleyAt eval_berkeleyAxiom)
end Berkeley_279.Theory
