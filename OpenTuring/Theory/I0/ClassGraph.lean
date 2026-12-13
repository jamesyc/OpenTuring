module
public import OpenTuring.Theory.I0.ClassMap
public import OpenTuring.SetTheory.Embeddings.FoundationClassGraph

/-! The proper ultrapower class map as an instance of the generic embedding API. -/
@[expose] public section

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Embeddings

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def Witness.classGraphEmbedding {height κ lower X U graph : V}
    (w : Witness height κ lower X U graph) :
    ClassGraphEmbedding (fun x y : V => x ∈ y) (fun x y : V => x ∈ y)
      (RelativeConstructible X) (RelativeConstructible X)
      (fun x y => RelativeConstructible X x ∧ MapAt X U x y) :=
  ClassGraphEmbedding.ofFoundation w.classMap
    (by
      intro x y
      constructor
      · rintro ⟨inside, edge⟩
        exact ⟨inside, w.classMap_value ⟨x, inside⟩ edge⟩
      · rintro ⟨inside, rfl⟩
        exact ⟨inside, w.classMap_at ⟨x, inside⟩⟩)
    w.classMap_elementary

end OpenTuring.Theory.I0
