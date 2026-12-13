module
public import OpenTuring.SetTheory.Embeddings.ClassGraph
public import OpenTuring.FirstOrder.MembershipFragment.ScopedBridge
public import Foundation.FirstOrder.SetTheory.Basic.Model

/-! Convert Foundation finite-formula elementarity to the generic class-graph API. -/
@[expose] public section

namespace OpenTuring.SetTheory.Embeddings

open FFL FFL.FirstOrder
open OpenTuring.FirstOrder.MembershipFragment.ScopedBridge

variable {V : Type u} {W : Type v} [SetStructure V] [SetStructure W]
variable {domain : V → Prop} {codomain : W → Prop} {graph : V → W → Prop}

local instance inducedSetStructure {A : Type*} [SetStructure A] (P : A → Prop) :
    SetStructure (Subtype P) := ⟨fun y x => x.val ∈ y.val⟩

/-- This adapter assumes only first-order elementarity and the graph's meaning.
Neither carrier needs to satisfy a named set theory. -/
def ClassGraphEmbedding.ofFoundation
    (map : Subtype domain → Subtype codomain)
    (represents : ∀ x y, graph x y ↔ ∃ h : domain x, (map ⟨x, h⟩).val = y)
    (preserves : ∀ {n : Nat} (p : SetTheorySemisentence n) (env : Fin n → Subtype domain),
      p.Evalb env ↔ p.Evalb (map ∘ env)) :
    ClassGraphEmbedding (fun x y : V => x ∈ y) (fun x y : W => x ∈ y)
      domain codomain graph where
  map := map
  represents := represents
  elementary p env := (toFoundation_eval p env).symm.trans
    ((preserves (toFoundation p) env).trans (toFoundation_eval p (map ∘ env)))

end OpenTuring.SetTheory.Embeddings
