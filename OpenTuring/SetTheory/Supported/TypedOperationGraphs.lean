module
public import OpenTuring.SetTheory.Supported.TypedOperations
public import OpenTuring.SetTheory.Supported.TowerSingletons
public import OpenTuring.SetTheory.Graphs.FunctionGraphValues

/-! Represented graphs of four concrete operations on an actual two-stage
tower slice. The graph laws evaluate to the previously proved object
constructors. No operation table, bounded satisfaction set, or finite bank
is assumed. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedOperations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem packedUnordered_defined (lower upper : V) :
    ℒₛₑₜ-function₁[V] (fun pair =>
      unorderedObject ladder top lower upper (kpair.π₁ pair) (kpair.π₂ pair)) :=
  Language.DefinableFunction₂.comp (hF := unordered_defined ladder top lower upper)
    (by definability) (by definability)

theorem packedIntersection_defined (lower upper : V) :
    ℒₛₑₜ-function₁[V] (fun pair =>
      intersectionObject ladder top lower upper (kpair.π₁ pair) (kpair.π₂ pair)) :=
  Language.DefinableFunction₂.comp (hF := intersection_defined ladder top lower upper)
    (by definability) (by definability)

noncomputable def singletonGraph (lower : V) : V :=
  functionGraphOver (value (types ladder top) lower) (singletonObject lower)
    (singletonObject_at_defined lower)

noncomputable def unorderedGraph (lower upper : V) : V :=
  functionGraphOver (value (types ladder top) lower ×ˢ value (types ladder top) lower)
    (fun pair => unorderedObject ladder top lower upper (kpair.π₁ pair) (kpair.π₂ pair))
    (packedUnordered_defined ladder top lower upper)

noncomputable def intersectionGraph (lower upper : V) : V :=
  functionGraphOver (value (types ladder top) upper ×ˢ value (types ladder top) upper)
    (fun pair => intersectionObject ladder top lower upper (kpair.π₁ pair) (kpair.π₂ pair))
    (packedIntersection_defined ladder top lower upper)

noncomputable def complementGraph (lower upper : V) : V :=
  functionGraphOver (value (types ladder top) upper) (complementObject ladder top lower upper)
    (complement_defined ladder top lower upper)

theorem singletonGraph_function {lower upper : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper) :
    singletonGraph ladder top lower ∈ value (types ladder top) upper ^ value (types ladder top) lower :=
  functionGraphOver_function _ _ _ _ fun _ inside =>
    singleton_mem ladder top upperIn lowerProper below inside

theorem unorderedGraph_function {lower upper : V}
    (upperIn : upper ∈ succ (top : V)) (upperProper : upper ≠ 0) :
    unorderedGraph ladder top lower upper ∈
      value (types ladder top) upper ^
        (value (types ladder top) lower ×ˢ value (types ladder top) lower) :=
  functionGraphOver_function _ _ _ _ fun _ _ => unordered_mem ladder top upperIn upperProper _ _

theorem intersectionGraph_function {lower upper : V}
    (upperIn : upper ∈ succ (top : V)) (upperProper : upper ≠ 0) :
    intersectionGraph ladder top lower upper ∈
      value (types ladder top) upper ^
        (value (types ladder top) upper ×ˢ value (types ladder top) upper) :=
  functionGraphOver_function _ _ _ _ fun _ _ => intersection_mem ladder top upperIn upperProper _ _

theorem complementGraph_function {lower upper : V}
    (upperIn : upper ∈ succ (top : V)) (upperProper : upper ≠ 0) :
    complementGraph ladder top lower upper ∈
      value (types ladder top) upper ^ value (types ladder top) upper :=
  functionGraphOver_function _ _ _ _ fun _ _ => complement_mem ladder top upperIn upperProper _

theorem singletonGraph_value {lower object : V}
    (inside : object ∈ value (types ladder top) lower) :
    value (singletonGraph ladder top lower) object = singletonObject lower object :=
  functionGraphOver_value _ _ _ inside

theorem unorderedGraph_value {lower upper first second : V}
    (firstIn : first ∈ value (types ladder top) lower)
    (secondIn : second ∈ value (types ladder top) lower) :
    value (unorderedGraph ladder top lower upper) (⟨first,second⟩ₖ : V) =
      unorderedObject ladder top lower upper first second := by
  simpa only [unorderedGraph,kpair.π₁_kpair,kpair.π₂_kpair] using
    functionGraphOver_value _ _ (packedUnordered_defined ladder top lower upper)
      (kpair_mem_iff.mpr ⟨firstIn,secondIn⟩)

theorem intersectionGraph_value {lower upper first second : V}
    (firstIn : first ∈ value (types ladder top) upper)
    (secondIn : second ∈ value (types ladder top) upper) :
    value (intersectionGraph ladder top lower upper) (⟨first,second⟩ₖ : V) =
      intersectionObject ladder top lower upper first second := by
  simpa only [intersectionGraph,kpair.π₁_kpair,kpair.π₂_kpair] using
    functionGraphOver_value _ _ (packedIntersection_defined ladder top lower upper)
      (kpair_mem_iff.mpr ⟨firstIn,secondIn⟩)

theorem complementGraph_value {lower upper object : V}
    (inside : object ∈ value (types ladder top) upper) :
    value (complementGraph ladder top lower upper) object = complementObject ladder top lower upper object :=
  functionGraphOver_value _ _ _ inside

theorem singletonGraph_extension {lower object : V}
    (inside : object ∈ value (types ladder top) lower) :
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (value (singletonGraph ladder top lower) object) lower = ({object} : V) := by
  rw [singletonGraph_value ladder top inside,singletonObject_extension]

theorem unorderedGraph_extension {lower upper first second : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (firstIn : first ∈ value (types ladder top) lower)
    (secondIn : second ∈ value (types ladder top) lower) :
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (value (unorderedGraph ladder top lower upper) (⟨first,second⟩ₖ : V)) lower = ({first,second} : V) := by
  rw [unorderedGraph_value ladder top firstIn secondIn]
  exact unordered_extension ladder top upperIn lowerProper below firstIn secondIn

theorem intersectionGraph_extension {lower upper first second : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (firstIn : first ∈ value (types ladder top) upper)
    (secondIn : second ∈ value (types ladder top) upper) :
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (value (intersectionGraph ladder top lower upper) (⟨first,second⟩ₖ : V)) lower =
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top) first lower ∩
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top) second lower := by
  rw [intersectionGraph_value ladder top firstIn secondIn]
  exact intersection_extension ladder top upperIn lowerProper below firstIn secondIn

theorem complementGraph_extension {lower upper object : V}
    (upperIn : upper ∈ succ (top : V)) (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (inside : object ∈ value (types ladder top) upper) :
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (value (complementGraph ladder top lower upper) object) lower =
        value (types ladder top) lower \
          objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object lower := by
  rw [complementGraph_value ladder top inside]
  exact complement_extension ladder top upperIn lowerProper below inside

end OpenTuring.SetTheory.Supported.Tower.TypedOperations
