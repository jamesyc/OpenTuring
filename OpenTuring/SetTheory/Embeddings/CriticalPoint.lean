module
public import OpenTuring.SetTheory.Embeddings.ClassGraph
public import OpenTuring.Logic.RankSemantics

/-! Critical points require a shared ambient membership structure. -/
@[expose] public section

namespace OpenTuring.SetTheory.Embeddings

variable {V : Type u} {E : V → V → Prop}
variable {domain codomain : V → Prop} {graph : V → V → Prop}

def ClassGraphEmbedding.IsCriticalPoint (j : ClassGraphEmbedding E E domain codomain graph)
    (point : Subtype domain) : Prop :=
  OpenTuring.Logic.FirstOrder.Internal.OrdinalLike E point.val ∧ (j.map point).val ≠ point.val ∧
    ∀ x : Subtype domain, E x.val point.val → (j.map x).val = x.val

end OpenTuring.SetTheory.Embeddings
