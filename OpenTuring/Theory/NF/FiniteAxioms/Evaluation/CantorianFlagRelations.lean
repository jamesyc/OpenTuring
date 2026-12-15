module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianRelationData

/-! Positive flag readback gives actual restricted singleton relations
between adjacent evaluated member sets. The totality and unique-preimage
statements are the inputs to internal finite support descent. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower OpenTuring.SetTheory.Recursion
open OpenTuring.SetTheory.Supported.Tower.TypedRelations
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} {ladder : ClosedLadder order} {top : Ordinal V}
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation
variable {placement : V} {base : arithmeticTranslation.Model V}

noncomputable def membersAt (ladder : ClosedLadder order) (top : Ordinal V)
    (placement : V) (base code : N) (index : Nat) : V :=
  objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
    (evalAt ladder top placement base code (index+1)) (level placement base index)

theorem Window.flag_relation_total (window : Window top placement base) (graph object : N)
    (holds : CantorianSelectors.Context.condition ladder top 0 (flagContext ladder top placement base graph object)) :
    RelationBijection.Total (membersAt ladder top placement base object 1) (membersAt ladder top placement base object 0)
      (SingletonGraphEdge ladder top (fun i : Fin 5 => level placement base i.val) (evalAt ladder top placement base graph 4)) := by
  have total : RelationBijection.Total
      (CantorianSelectors.Context.failureSource ladder top (failureContext ladder top placement base graph object))
      (CantorianSelectors.Context.failureTarget ladder top (failureContext ladder top placement base graph object))
      (CantorianSelectors.Context.failureRelation ladder top (failureContext ladder top placement base graph object)) :=
    (window.flag_condition 0 graph object).mp holds
  have pulled := RelationBijection.total_reindex (window.target_image graph object) total
  intro source sourceIn
  have sourceMember : source ∈ CantorianSelectors.Context.failureSource ladder top
      (failureContext ladder top placement base graph object) := by
    rw [window.failure_source]
    exact sourceIn
  obtain ⟨target,targetIn,edge⟩ := pulled source sourceMember
  exact ⟨target,targetIn,(window.failure_relation graph object source (singletonObject (level placement base 0) target)).mp edge⟩

theorem Window.flag_relation_onto (window : Window top placement base) (graph object : N)
    (holds : CantorianSelectors.Context.condition ladder top 1 (flagContext ladder top placement base graph object)) :
    RelationBijection.Onto (membersAt ladder top placement base object 1) (membersAt ladder top placement base object 0)
      (SingletonGraphEdge ladder top (fun i : Fin 5 => level placement base i.val) (evalAt ladder top placement base graph 4)) := by
  have onto : RelationBijection.Onto
      (CantorianSelectors.Context.failureSource ladder top (failureContext ladder top placement base graph object))
      (CantorianSelectors.Context.failureTarget ladder top (failureContext ladder top placement base graph object))
      (CantorianSelectors.Context.failureRelation ladder top (failureContext ladder top placement base graph object)) :=
    (window.flag_condition 1 graph object).mp holds
  have pulled := RelationBijection.onto_reindex (window.target_image graph object) onto
  intro target targetIn
  obtain ⟨source,sourceIn,edge⟩ := pulled target targetIn
  rw [window.failure_source] at sourceIn
  exact ⟨source,sourceIn,(window.failure_relation graph object source (singletonObject (level placement base 0) target)).mp edge⟩

theorem Window.flag_relation_reflects (window : Window top placement base) (graph object : N)
    (holds : CantorianSelectors.Context.condition ladder top 2 (flagContext ladder top placement base graph object)) :
    RelationBijection.ReflectsEquality (membersAt ladder top placement base object 1) (membersAt ladder top placement base object 0)
      (SingletonGraphEdge ladder top (fun i : Fin 5 => level placement base i.val) (evalAt ladder top placement base graph 4)) := by
  have reflects : RelationBijection.ReflectsEquality
      (CantorianSelectors.Context.failureSource ladder top (failureContext ladder top placement base graph object))
      (CantorianSelectors.Context.failureTarget ladder top (failureContext ladder top placement base graph object))
      (CantorianSelectors.Context.failureRelation ladder top (failureContext ladder top placement base graph object)) :=
    (window.flag_condition 2 graph object).mp holds
  have pulled := RelationBijection.reflects_reindex (window.target_image graph object)
    (fun _ _ _ _ same => singletonObject_injective same) reflects
  rw [window.failure_source] at pulled
  intro first firstIn second secondIn other otherIn partner partnerIn edge otherEdge
  exact pulled first firstIn second secondIn other otherIn partner partnerIn
    ((window.failure_relation graph object first (singletonObject (level placement base 0) second)).mpr edge)
    ((window.failure_relation graph object other (singletonObject (level placement base 0) partner)).mpr otherEdge)

theorem Window.flag_relation_unique (window : Window top placement base) (graph object : N)
    (holds : CantorianSelectors.Context.condition ladder top 2 (flagContext ladder top placement base graph object))
    (first second partner : V)
    (firstEdge : RestrictedSingletonGraphEdge ladder top (fun i : Fin 5 => level placement base i.val)
      (evalAt ladder top placement base graph 4) (evalAt ladder top placement base object 2)
      (evalAt ladder top placement base object 1) first partner)
    (secondEdge : RestrictedSingletonGraphEdge ladder top (fun i : Fin 5 => level placement base i.val)
      (evalAt ladder top placement base graph 4) (evalAt ladder top placement base object 2)
      (evalAt ladder top placement base object 1) second partner) : first = second :=
  (window.flag_relation_reflects graph object holds first firstEdge.1 partner firstEdge.2.1
    second secondEdge.1 partner secondEdge.2.1 firstEdge.2.2 secondEdge.2.2).mpr rfl

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
