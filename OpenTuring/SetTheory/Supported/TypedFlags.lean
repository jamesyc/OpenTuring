module
public import OpenTuring.SetTheory.Supported.TypedOperationDefinability
public import OpenTuring.SetTheory.Recursion.DefinableConditionals

/-! Truth values represented by the full or empty extension at two
proper stages. A definable condition varying with a represented context
gives a definable object-valued flag. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedOperations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def flagObject (lower upper : V) (condition : Prop) : V :=
  open Classical in
  if condition then complementObject ladder top lower upper emptyPreobject else emptyPreobject

theorem flagObject_context_defined (lower upper : V → V) (condition : V → Prop)
    (lowerDefined : ℒₛₑₜ-function₁[V] lower) (upperDefined : ℒₛₑₜ-function₁[V] upper)
    (conditionDefined : ℒₛₑₜ-predicate[V] condition) :
    ℒₛₑₜ-function₁[V] (fun context => flagObject ladder top (lower context) (upper context) (condition context)) := by
  unfold flagObject
  apply conditional_defined conditionDefined
  · exact Language.DefinableFunction₃.comp (hF := complement_uniform_defined ladder top)
      lowerDefined upperDefined (Language.DefinableFunction.const emptyPreobject)
  · exact Language.DefinableFunction.const emptyPreobject

theorem flagObject_mem {lower upper : V}
    (upperIn : upper ∈ succ (top : V)) (upperProper : upper ≠ 0) (condition : Prop) :
    flagObject ladder top lower upper condition ∈ value (types ladder top) upper := by
  classical
  by_cases holds : condition
  · simpa only [flagObject,holds,ite_true] using complement_mem ladder top upperIn upperProper (lower := lower) emptyPreobject
  · simpa only [flagObject,holds,ite_false] using empty_mem ladder top upperIn upperProper

theorem flagObject_reads {lower upper point : V}
    (upperIn : upper ∈ succ (top : V)) (upperProper : upper ≠ 0)
    (lowerProper : lower ≠ 0) (below : lower ∈ upper)
    (pointIn : point ∈ value (types ladder top) lower) (condition : Prop) :
    point ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (flagObject ladder top lower upper condition) lower ↔ condition := by
  classical
  by_cases holds : condition
  · simp only [flagObject,holds,ite_true]
    rw [complement_extension ladder top upperIn lowerProper below (empty_mem ladder top upperIn upperProper),
      objectExtension_empty,mem_sdiff_iff]
    simp only [pointIn,not_mem_empty,not_false_eq_true,and_self]
  · simp only [flagObject,holds,ite_false,objectExtension_empty,not_mem_empty]

end OpenTuring.SetTheory.Supported.Tower.TypedOperations
