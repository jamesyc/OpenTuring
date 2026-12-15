module
public import OpenTuring.SetTheory.Graphs.BijectionConditions
public import OpenTuring.SetTheory.Order.GlobalSelection

/-! Uniform coherent counterexamples to equality reflection of a bounded
relation. Four component witnesses are read from one selected represented
tuple. Their agreement is proved from that common tuple, rather than from
independent witness choices. -/
@[expose] public section
namespace OpenTuring.SetTheory.Graphs.RelationBijection
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def firstSource (tuple : V) : V := kpair.π₁ tuple
noncomputable def firstTarget (tuple : V) : V := kpair.π₁ (kpair.π₂ tuple)
noncomputable def secondSource (tuple : V) : V := kpair.π₁ (kpair.π₂ (kpair.π₂ tuple))
noncomputable def secondTarget (tuple : V) : V := kpair.π₂ (kpair.π₂ (kpair.π₂ tuple))

def Failure (source target : V → V) (relation : V → V → V → Prop) (context tuple : V) : Prop :=
  firstSource tuple ∈ source context ∧ firstTarget tuple ∈ target context ∧
  secondSource tuple ∈ source context ∧ secondTarget tuple ∈ target context ∧
  relation context (firstSource tuple) (firstTarget tuple) ∧
  relation context (secondSource tuple) (secondTarget tuple) ∧
    ¬(firstSource tuple = secondSource tuple ↔ firstTarget tuple = secondTarget tuple)

theorem failure_defined {source target : V → V} {relation : V → V → V → Prop}
    (sourceDefined : ℒₛₑₜ-function₁[V] source) (targetDefined : ℒₛₑₜ-function₁[V] target)
    (relationDefined : ℒₛₑₜ-relation₃[V] relation) :
    ℒₛₑₜ-relation[V] (Failure source target relation) := by
  let _ := sourceDefined
  let _ := targetDefined
  let _ := relationDefined
  unfold Failure firstSource firstTarget secondSource secondTarget
  definability

theorem failure_exists_iff {source target : V → V} {relation : V → V → V → Prop} (context : V) :
    (∃ tuple, Failure source target relation context tuple) ↔
      ¬ReflectsEquality (source context) (target context) (relation context) := by
  classical
  constructor
  · rintro ⟨tuple,one,two,three,four,edge,other,different⟩ reflects
    exact different (reflects _ one _ two _ three _ four edge other)
  · intro absent
    unfold ReflectsEquality at absent
    push Not at absent
    obtain ⟨x,xIn,y,yIn,x',xIn',y',yIn',edge,other,different⟩ := absent
    refine ⟨(⟨x,⟨y,⟨x',y'⟩ₖ⟩ₖ⟩ₖ : V),?_⟩
    simpa only [Failure,firstSource,firstTarget,secondSource,secondTarget,
      kpair.π₁_kpair,kpair.π₂_kpair] using
      (show x ∈ source context ∧ y ∈ target context ∧ x' ∈ source context ∧ y' ∈ target context ∧
        relation context x y ∧ relation context x' y' ∧ ¬(x = x' ↔ y = y') from
        ⟨xIn,yIn,xIn',yIn',edge,other,by tauto⟩)

noncomputable def counterexample (order : DefinableGlobalWellOrder V)
    (source target : V → V) (relation : V → V → V → Prop)
    (sourceDefined : ℒₛₑₜ-function₁[V] source) (targetDefined : ℒₛₑₜ-function₁[V] target)
    (relationDefined : ℒₛₑₜ-relation₃[V] relation) (context : V) : V :=
  order.select (Failure source target relation)
    (failure_defined sourceDefined targetDefined relationDefined) context

theorem counterexample_defined (order : DefinableGlobalWellOrder V)
    {source target : V → V} {relation : V → V → V → Prop}
    (sourceDefined : ℒₛₑₜ-function₁[V] source) (targetDefined : ℒₛₑₜ-function₁[V] target)
    (relationDefined : ℒₛₑₜ-relation₃[V] relation) :
    ℒₛₑₜ-function₁[V] (counterexample order source target relation sourceDefined targetDefined relationDefined) :=
  order.select_defined (failure_defined sourceDefined targetDefined relationDefined)

theorem counterexample_spec (order : DefinableGlobalWellOrder V)
    {source target : V → V} {relation : V → V → V → Prop}
    (sourceDefined : ℒₛₑₜ-function₁[V] source) (targetDefined : ℒₛₑₜ-function₁[V] target)
    (relationDefined : ℒₛₑₜ-relation₃[V] relation) {context : V}
    (fails : ¬ReflectsEquality (source context) (target context) (relation context)) :
    Failure source target relation context
      (counterexample order source target relation sourceDefined targetDefined relationDefined context) :=
  order.select_spec (failure_defined sourceDefined targetDefined relationDefined) context
    ((failure_exists_iff context).mpr fails)

end OpenTuring.SetTheory.Graphs.RelationBijection
