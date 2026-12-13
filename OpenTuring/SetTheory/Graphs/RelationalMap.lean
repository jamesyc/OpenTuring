module
public import OpenTuring.SetTheory.Graphs.TupleCode
@[expose] public section

namespace OpenTuring.SetTheory.Graph

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A model-internal injective self-map preserving membership and the
specified relation on a fixed finite number of arguments. -/
structure RelationalSelfMap (N : V) (arity : Nat) (P : V → Prop) (j : V) : Prop where
  function : j ∈ N ^ N
  injective : Injective j
  member : ∀ x y u v, ⟨x,u⟩ₖ ∈ j → ⟨y,v⟩ₖ ∈ j → x ∈ y → u ∈ v
  relation : ∀ source target : Fin arity → V,
    (∀ i, source i ∈ N) → P (tupleCode source) →
      (∀ i, ⟨source i,target i⟩ₖ ∈ j) → P (tupleCode target)

end OpenTuring.SetTheory.Graph
