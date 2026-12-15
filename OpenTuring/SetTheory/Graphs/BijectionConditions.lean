module
public import OpenTuring.SetTheory.Graphs.Bijections

/-! Totality, surjectivity, and equality reflection on a bounded relation
construct an actual internal bijection graph. The ambient relation may have
additional pairs outside the two displayed domains. -/
@[expose] public section
namespace OpenTuring.SetTheory.Graphs.RelationBijection
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

def Total (source target : V) (relation : V → V → Prop) : Prop :=
  ∀ x ∈ source, ∃ y ∈ target, relation x y

def Onto (source target : V) (relation : V → V → Prop) : Prop :=
  ∀ y ∈ target, ∃ x ∈ source, relation x y

def ReflectsEquality (source target : V) (relation : V → V → Prop) : Prop :=
  ∀ x ∈ source, ∀ y ∈ target, ∀ x' ∈ source, ∀ y' ∈ target,
    relation x y → relation x' y' → (x = x' ↔ y = y')

theorem total_uniform_defined {source target : V → V} {relation : V → V → V → Prop}
    (sourceDefined : ℒₛₑₜ-function₁[V] source) (targetDefined : ℒₛₑₜ-function₁[V] target)
    (relationDefined : ℒₛₑₜ-relation₃[V] relation) :
    ℒₛₑₜ-predicate[V] (fun context => Total (source context) (target context) (relation context)) := by
  let _ := sourceDefined
  let _ := targetDefined
  let _ := relationDefined
  unfold Total
  definability

theorem onto_uniform_defined {source target : V → V} {relation : V → V → V → Prop}
    (sourceDefined : ℒₛₑₜ-function₁[V] source) (targetDefined : ℒₛₑₜ-function₁[V] target)
    (relationDefined : ℒₛₑₜ-relation₃[V] relation) :
    ℒₛₑₜ-predicate[V] (fun context => Onto (source context) (target context) (relation context)) := by
  let _ := sourceDefined
  let _ := targetDefined
  let _ := relationDefined
  unfold Onto
  definability

theorem reflects_uniform_defined {source target : V → V} {relation : V → V → V → Prop}
    (sourceDefined : ℒₛₑₜ-function₁[V] source) (targetDefined : ℒₛₑₜ-function₁[V] target)
    (relationDefined : ℒₛₑₜ-relation₃[V] relation) :
    ℒₛₑₜ-predicate[V] (fun context => ReflectsEquality (source context) (target context) (relation context)) := by
  let _ := sourceDefined
  let _ := targetDefined
  let _ := relationDefined
  unfold ReflectsEquality
  definability

theorem represented_bijection {source target : V} {relation : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] relation)
    (total : Total source target relation) (onto : Onto source target relation)
    (reflects : ReflectsEquality source target relation) :
    Bijection source target (boundedRelationGraph source target relation defined) := by
  have function : boundedRelationGraph source target relation defined ∈ target ^ source := by
    apply boundedRelationGraph_function defined
    intro x inside
    obtain ⟨y,yIn,edge⟩ := total x inside
    refine ⟨y,⟨yIn,edge⟩,?_⟩
    intro y' other
    exact ((reflects x inside y' other.1 x inside y yIn other.2 edge).mp rfl)
  apply bijection_iff.mpr
  refine ⟨function,?_,mem_ext_iff.mpr fun y => ?_⟩
  · intro x x' y first second
    obtain ⟨xIn,yIn,one⟩ := boundedRelationGraph_reads.mp first
    obtain ⟨xIn',_,two⟩ := boundedRelationGraph_reads.mp second
    exact (reflects x xIn y yIn x' xIn' y yIn one two).mpr rfl
  · constructor
    · intro member
      obtain ⟨x,edge⟩ := mem_range_iff.mp member
      exact (mem_of_mem_functions function edge).2
    · intro inside
      obtain ⟨x,xIn,edge⟩ := onto y inside
      exact mem_range_iff.mpr ⟨x,boundedRelationGraph_reads.mpr ⟨xIn,inside,edge⟩⟩

end OpenTuring.SetTheory.Graphs.RelationBijection
