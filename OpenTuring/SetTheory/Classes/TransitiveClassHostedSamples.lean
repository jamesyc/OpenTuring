module
public import OpenTuring.SetTheory.Classes.TransitiveClassHomogeneity
public import OpenTuring.SetTheory.Classes.OrdinalSampleEnumerations

/-! Actual increasing inner-model sequences from ambient hosted samples.
Both the sample and its order-type graph belong to the inner class, so the
inverse graph is a represented inner sequence at the requested internal
length. The ambient containing set need not belong to the inner model. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

variable {A : Type u} {V : Type} {M : Algebra A} (context : SquareContext M V)
variable [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (readsMembership : ∀ x y : V, context.mem x y ↔ x ∈ y)
include readsMembership
local notation "Point" => Subtype P

theorem OrderTypeWitness.increasing_inner {sample length graph : Point}
    (witness : context.OrderTypeWitness context.mem sample.val length.val graph.val)
    (ordinals : ∀ x ∈ sample, IsOrdinal x) :
    OpenTuring.SetTheory.Order.OrdinalSample.Enumerates length sample (reverseGraph graph) := by
  have same : context.mem = (fun x y : V => x ∈ y) :=
    funext fun x => funext fun y => propext (readsMembership x y)
  have function : IsFunction graph.val ∧ SetTheory.domain graph.val = sample.val := by
    have onDomain := witness.functionOn
    rw [same] at onDomain
    exact (OpenTuring.SetTheory.Arithmetic.functionOn_iff graph.val sample.val).mp onDomain
  have onto : SetTheory.range graph.val = length.val := by
    apply mem_ext_iff.mpr
    intro y
    rw [mem_range_iff]
    refine (exists_congr fun x => ?_).trans ((witness.onto y).symm.trans (readsMembership y length.val))
    rw [same,OpenTuring.SetTheory.Arithmetic.at_iff]
  have outerFunction : graph.val ∈ length.val ^ sample.val := by
    simpa only [onto,function.2] using isFunction_iff.mp function.1
  have innerFunction := (TransitiveClass.function_iff graph sample length).mpr outerFunction
  have innerOnto : SetTheory.range graph = length :=
    Subtype.val_injective ((TransitiveClass.range_val graph).trans onto)
  apply OpenTuring.SetTheory.Order.OrdinalSample.Enumerates.of_inverse_order
    ((TransitiveClass.ordinal_iff length).mpr (context.ordinal_native readsMembership witness.ordinal))
    innerFunction innerOnto ordinals
  intro x y i j first second
  exact (readsMembership x.val y.val).symm.trans
    ((witness.order x.val y.val i.val j.val
      ((context.transitiveClass_at_iff readsMembership graph x i).mpr first)
      ((context.transitiveClass_at_iff readsMembership graph y j).mpr second)).trans
      (readsMembership i.val j.val))

theorem LongHostedSamples.increasing_inner {host : A} {set : V}
    (hostReading : ∀ point, context.square.rel host point point ↔ P point)
    (samples : context.LongHostedSamples host (ω : V) set)
    (ordinals : ∀ point, context.mem point set → IsOrdinal point)
    (length : Point) (natural : length ∈ (ω : Point)) :
    ∃ sample sequence : Point,
      OpenTuring.SetTheory.Order.OrdinalSample.Enumerates length sample sequence ∧
      OpenTuring.SetTheory.Membership.Subset context.mem sample.val set := by
  have outerNatural : length.val ∈ (ω : V) := by
    rw [←(TransitiveClass.inclusion (P := P)).map_omega]
    exact natural
  obtain ⟨sample,sampleHost,inSet,graph,graphHost,orderType⟩ := samples length.val
    ((readsMembership length.val (ω : V)).mpr outerNatural)
  let innerSample : Point := ⟨sample,(hostReading sample).mp sampleHost⟩
  let innerGraph : Point := ⟨graph,(hostReading graph).mp graphHost⟩
  have enumerates := orderType.increasing_inner context readsMembership
    (sample := innerSample) (length := length) (graph := innerGraph)
    (fun point inside => (TransitiveClass.ordinal_iff point).mpr
      (ordinals point.val (inSet point.val ((readsMembership point.val sample).mpr inside))))
  exact ⟨innerSample,reverseGraph innerGraph,enumerates,inSet⟩

end OpenTuring.SquareRepresentation.SquareContext
