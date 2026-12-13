module
import OpenTuring.Theory.Berkeley.GraphEquivalence

open OpenTuring.Logic.Membership

open OpenTuring.SetTheory.Graph

-- Use the library's own graph sentence as a client of the emitted-sentence API.
example : OpenTuring.Logic.Membership.Theory.Consistent (OpenTuring.Logic.AxiomSet.adjoin OpenTuring.Theory.ZF.Axiom graphSentence) ↔ OpenTuring.Theory.Berkeley.zfBerkeley.Consistent :=
  OpenTuring.Theory.Berkeley.extensionConsistent_iff_of_graph graphSentence_closed
    (fun mem _ _ => eval_graphSentence mem)
