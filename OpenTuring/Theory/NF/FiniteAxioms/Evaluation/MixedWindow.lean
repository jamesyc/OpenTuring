module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianFlagRelations
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CantorianMixedClauses
public import OpenTuring.SetTheory.Supported.RelationGraphDefinitions

/-! The concrete full mixed graph for adjacent evaluated sets. Its
representation premise is precisely a finite pointwise support for those
complete member sets; equality of canonical domains follows from flags. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Actions OpenTuring.SetTheory.Supported.Tower OpenTuring.SetTheory.Recursion
open OpenTuring.SetTheory.Supported.Tower.TypedRelations
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open OpenTuring.Encoding.Pairing.Square
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} {ladder : ClosedLadder order} {top : Ordinal V}
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation
variable {placement : V} {base : arithmeticTranslation.Model V}

noncomputable def mixedContext (ladder : ClosedLadder order) (top : Ordinal V)
    (placement : V) (base object : N) : V :=
  contextAt placement base 4 (evalAt ladder top placement base object 2) (evalAt ladder top placement base (imageCode object) 2)

theorem Window.mixed_stage (window : Window top placement base) (object : N) (index : Fin 5) :
    CantorianSelectors.Context.mixedLevels index (mixedContext ladder top placement base object) =
      level placement base index.val :=
  window.context_level 4 ⟨index.val,by omega⟩ ⟨index.val+1,by omega⟩
    (by change 4+(index.val+1) = index.val+5; omega) _ _

theorem Window.mixed_slice (window : Window top placement base) (object : N) :
    ProperSlice top (fun i => CantorianSelectors.Context.mixedLevels i (mixedContext ladder top placement base object)) := by
  rw [funext (window.mixed_stage (ladder := ladder) object)]
  simpa only [Nat.zero_add] using window.slice_from (length := 3) 0 (by decide)

theorem Window.mixed_source (window : Window top placement base) (object : N) :
    CantorianSelectors.Context.source ladder top (mixedContext ladder top placement base object) =
      membersAt ladder top placement base object 1 := by
  change objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
    (SelectorContext.first (mixedContext ladder top placement base object))
    (CantorianSelectors.Context.mixedLevels 1 (mixedContext ladder top placement base object)) = _
  rw [window.mixed_stage]
  simp only [mixedContext,contextAt,SelectorContext.first_pack]
  rfl

theorem Window.mixed_target (window : Window top placement base) (object : N) :
    CantorianSelectors.Context.target ladder top (mixedContext ladder top placement base object) =
      membersAt ladder top placement base object 0 := by
  change singletonPreimage ladder top
    (CantorianSelectors.Context.mixedLevels 0 (mixedContext ladder top placement base object))
    (CantorianSelectors.Context.mixedLevels 1 (mixedContext ladder top placement base object))
    (SelectorContext.second (mixedContext ladder top placement base object)) = _
  rw [window.mixed_stage,window.mixed_stage]
  simp only [mixedContext,contextAt,SelectorContext.second_pack]
  have imageValue := window.eval_singletonImage (ladder := ladder) object 0 0
  change evalAt ladder top placement base (imageCode object) 2 = _ at imageValue
  rw [imageValue]
  exact singletonPreimage_image ladder top (window.slice_from 0 (by decide)) (window.eval_typed object 1)

theorem Window.flag_domain_eq (window : Window top placement base) (graph object : N)
    (flags : ∀ index, CantorianSelectors.Context.condition ladder top index (flagContext ladder top placement base graph object)) :
    CanonicalEnumeration.domain order (membersAt ladder top placement base object 1) =
      CanonicalEnumeration.domain order (membersAt ladder top placement base object 0) := by
  have represented := RelationBijection.represented_bijection
    (singleton_graph_edge_defined ladder top (fun i : Fin 5 => level placement base i.val) (evalAt ladder top placement base graph 4))
    (window.flag_relation_total graph object (flags 0)) (window.flag_relation_onto graph object (flags 1))
    (window.flag_relation_reflects graph object (flags 2))
  exact CanonicalEnumeration.domain_eq_of_bijection order represented

def MixedSupport (ladder : ClosedLadder order) (top : Ordinal V) (placement : V) (base object : N) : Prop :=
  ∃ support, InternallyFinite support ∧ support ⊆ tokens (pool ladder top) (level placement base 4) ∧
    ∀ moving ∈ automorphisms (pool ladder top) (books ladder top) (level placement base 4),
      Fixes moving support →
        Fixes (chainObjectMaps ladder top (fun i : Fin 5 => level placement base i.val) moving 1)
          (membersAt ladder top placement base object 1) ∧
        Fixes (chainObjectMaps ladder top (fun i : Fin 5 => level placement base i.val) moving 0)
          (membersAt ladder top placement base object 0)

def NamedIndicesAgree (ladder : ClosedLadder order) (top : Ordinal V)
    (placement : V) (base cutoff : N) : Prop :=
  ∀ graph object : N, graph < cutoff → object < cutoff →
    (∀ index : Fin 3, Tags.evenCode graph
      (Numerical.binaryValue (OperationTag.flag index) graph (frameCode object)) < cutoff) →
    (∀ index, CantorianSelectors.Context.condition ladder top index (flagContext ladder top placement base graph object)) →
    ∀ term : N, term < cutoff →
    evalAt ladder top placement base term 1 ∈ membersAt ladder top placement base object 1 →
    evalAt ladder top placement base term 0 ∈ membersAt ladder top placement base object 0 →
    CanonicalEnumeration.index order (membersAt ladder top placement base object 1)
        (evalAt ladder top placement base term 1) =
      CanonicalEnumeration.index order (membersAt ladder top placement base object 0)
        (evalAt ladder top placement base term 0)

def BoundedFlagsHaveSupport (ladder : ClosedLadder order) (top : Ordinal V)
    (placement : V) (base cutoff : N) : Prop :=
  ∀ graph object : N, graph < cutoff → object < cutoff →
    (∀ index : Fin 3, Tags.evenCode graph
      (Numerical.binaryValue (OperationTag.flag index) graph (frameCode object)) < cutoff) →
    (∀ index, CantorianSelectors.Context.condition ladder top index (flagContext ladder top placement base graph object)) →
    MixedSupport ladder top placement base object

theorem Window.members_typed (window : Window top placement base) (object : N) (index : Fin 5) :
    membersAt ladder top placement base object index.val ⊆ value (types ladder top) (level placement base index.val) :=
  extension_typed ladder top (height := level placement base (index.val+1)) (level := level placement base index.val)
    (window.slice.bounded index.succ) (window.slice.proper index.succ) (window.slice.proper index.castSucc)
    (window.increasing index) (window.eval_typed object index.succ)

theorem Window.mixed_extension (window : Window top placement base) (graph object : N)
    (flags : ∀ index, CantorianSelectors.Context.condition ladder top index (flagContext ladder top placement base graph object))
    (supported : MixedSupport ladder top placement base object) :
    objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (evalAt ladder top placement base (Numerical.binaryValue 22 object (imageCode object)) 4) (level placement base 3) =
    mixedImage ladder top (fun i : Fin 5 => level placement base i.val)
      (membersAt ladder top placement base object 1) (membersAt ladder top placement base object 0) := by
  obtain ⟨support,finite,typed,fixed⟩ := supported
  have domainEq : CanonicalEnumeration.domain order
      (CantorianSelectors.Context.source ladder top (mixedContext ladder top placement base object)) =
    CanonicalEnumeration.domain order (CantorianSelectors.Context.target ladder top (mixedContext ladder top placement base object)) := by
    rw [window.mixed_source,window.mixed_target]
    exact window.flag_domain_eq graph object flags
  have stages := funext (window.mixed_stage (ladder := ladder) object)
  have actual := CantorianSelectors.mixed_extension ladder top (context := mixedContext ladder top placement base object)
    (support := support) (window.mixed_slice object) domainEq finite
    (by rw [window.mixed_stage]; exact typed)
    (by
      rw [window.mixed_stage object 4,stages,window.mixed_source]
      exact fun moving inside fixes => (fixed moving inside fixes).1)
    (by
      rw [window.mixed_stage object 4,stages,window.mixed_target]
      exact fun moving inside fixes => (fixed moving inside fixes).2)
  rw [window.mixed_stage,stages,window.mixed_source,window.mixed_target] at actual
  rw [window.eval_mixed]
  exact actual

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
