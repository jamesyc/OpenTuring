module
public import OpenTuring.Machine.Binary.StateEncoding
public import Mathlib.Logic.Embedding.Basic

/-! Use Mathlib embeddings at the boundary with standard execution semantics. -/
@[expose] public section
namespace OpenTuring.Machine.Binary.StateEncoding

def embedding {Q : Type*} (labels : StateEncoding Q) : Q ↪ Nat :=
  ⟨labels.code, labels.injective⟩

def ofEmbedding {Q : Type*} (states : List Q) (covers : ∀ q, q ∈ states)
    (code : Q ↪ Nat) : StateEncoding Q :=
  ⟨states, covers, code, code.injective⟩

end OpenTuring.Machine.Binary.StateEncoding
