module
public import OpenTuring.SetTheory.Supported.CanonicalMixedGraphs
public import OpenTuring.SetTheory.Graphs.ContextReplacement

/-! Uniform definitions of full canonical mixed graphs. The five stages
and the two actual member sets may vary with a represented context. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedRelations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs
open CanonicalEnumeration

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

theorem mixedPoint_context_defined (levels : Fin 5 → V → V) (source target : V → V)
    (levelsDefined : ∀ i, ℒₛₑₜ-function₁[V] (levels i))
    (sourceDefined : ℒₛₑₜ-function₁[V] source) (targetDefined : ℒₛₑₜ-function₁[V] target) :
    ℒₛₑₜ-function₂[V] (fun context point =>
      mixedPoint ladder top (fun i => levels i context) (source context) (target context) point) := by
  unfold mixedPoint
  apply Language.DefinableFunction₅.comp (hF := ordered_uniform_defined ladder top)
  · exact Language.DefinableFunction₁.comp (hF := levelsDefined 1) (Language.DefinableFunction.projection 0)
  · exact Language.DefinableFunction₁.comp (hF := levelsDefined 2) (Language.DefinableFunction.projection 0)
  · exact Language.DefinableFunction₁.comp (hF := levelsDefined 3) (Language.DefinableFunction.projection 0)
  · exact Language.DefinableFunction.projection 1
  · apply Language.DefinableFunction₂.comp (hF := singletonObject_defined)
    · exact Language.DefinableFunction₁.comp (hF := levelsDefined 0) (Language.DefinableFunction.projection 0)
    · exact Language.DefinableFunction₃.comp (hF := matchValue_defined order)
        (Language.DefinableFunction₁.comp (hF := sourceDefined) (Language.DefinableFunction.projection 0))
        (Language.DefinableFunction₁.comp (hF := targetDefined) (Language.DefinableFunction.projection 0))
        (Language.DefinableFunction.projection 1)

theorem mixedImage_context_defined (levels : Fin 5 → V → V) (source target : V → V)
    (levelsDefined : ∀ i, ℒₛₑₜ-function₁[V] (levels i))
    (sourceDefined : ℒₛₑₜ-function₁[V] source) (targetDefined : ℒₛₑₜ-function₁[V] target) :
    ℒₛₑₜ-function₁[V] (fun context =>
      mixedImage ladder top (fun i => levels i context) (source context) (target context)) := by
  exact contextImage_defined sourceDefined
    (mixedPoint_context_defined ladder top levels source target levelsDefined sourceDefined targetDefined)

theorem mixedObject_context_defined (levels : Fin 5 → V → V) (source target : V → V)
    (levelsDefined : ∀ i, ℒₛₑₜ-function₁[V] (levels i))
    (sourceDefined : ℒₛₑₜ-function₁[V] source) (targetDefined : ℒₛₑₜ-function₁[V] target) :
    ℒₛₑₜ-function₁[V] (fun context =>
      mixedObject ladder top (fun i => levels i context) (source context) (target context)) := by
  unfold mixedObject
  exact Language.DefinableFunction₃.comp
    (hF := extensionChoice_uniform_defined order (pool ladder top) (books ladder top) (decoders ladder top))
    (Language.DefinableFunction₂.comp (Language.DefinableFunction.const _) (levelsDefined 4))
    (levelsDefined 3)
    (mixedImage_context_defined ladder top levels source target levelsDefined sourceDefined targetDefined)

noncomputable def singletonPreimage (lower upper object : V) : V :=
  sep (value (types ladder top) lower)
    (fun point => singletonObject lower point ∈
      objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object upper)
    (by let _ := singletonObject_at_defined (V := V) lower; definability)

theorem mem_singletonPreimage {lower upper object point : V} :
    point ∈ singletonPreimage ladder top lower upper object ↔
      point ∈ value (types ladder top) lower ∧ singletonObject lower point ∈
        objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object upper := mem_sep_iff

theorem singletonPreimage_defined : ℒₛₑₜ-function₃[V] (singletonPreimage ladder top) := by
  let _ := singletonObject_defined (V := V)
  let _ := objectExtension_uniform_defined (pool ladder top) (books ladder top) (decoders ladder top)
  have reads : ℒₛₑₜ-relation₄[V] (fun output lower upper object : V =>
      ∀ point, point ∈ output ↔ point ∈ value (types ladder top) lower ∧
        singletonObject lower point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object upper) := by
    definability
  exact reads.of_iff fun v => by
    change v 0 = singletonPreimage ladder top (v 1) (v 2) (v 3) ↔ _
    rw [mem_ext_iff]
    simp only [mem_singletonPreimage]

theorem singletonPreimage_typed (lower upper object : V) :
    singletonPreimage ladder top lower upper object ⊆ value (types ladder top) lower :=
  fun _ inside => (mem_singletonPreimage ladder top).mp inside |>.1

end OpenTuring.SetTheory.Supported.Tower.TypedRelations
