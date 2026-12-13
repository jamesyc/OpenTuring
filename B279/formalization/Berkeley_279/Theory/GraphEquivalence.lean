module
public import Berkeley_279.Interpretation.GraphTheory
public import Berkeley_279.Theory.AxiomSemantics
public import OpenTuring.Theory.Berkeley.GraphEquivalence
@[expose] public section

namespace Berkeley_279.Theory

theorem graph_berkeley_equiConsistent : GraphTheory.Consistent ↔ Consistent :=
  OpenTuring.Theory.Berkeley.extensionConsistent_iff_of_graph GraphTheory.sentence_closed
    (fun mem _ _ => GraphTheory.eval_sentence mem)

theorem native_consistent_of_berkeley_consistent (h : Consistent) :
    OpenTuring.Calculus.CGB2.BeforeAX.Consistent Source.extraAxioms :=
  GraphTheory.native_consistent_of_consistent (graph_berkeley_equiConsistent.mpr h)

end Berkeley_279.Theory
