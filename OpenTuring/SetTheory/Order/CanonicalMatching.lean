module
public import OpenTuring.SetTheory.Order.CanonicalEnumeration

/-! Matching two actual sets through their canonical enumeration domains.
An equality of domains gives a represented bijection. A separate index
equality identifies particular matched elements; domain equality alone is
never used to identify the two enumeration maps. -/
@[expose] public section
namespace OpenTuring.SetTheory.Order.CanonicalEnumeration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (order : DefinableGlobalWellOrder V)

noncomputable def matchValue (source target object : V) : V :=
  value (graph order target) (index order source object)

theorem matchValue_defined : ℒₛₑₜ-function₃[V] (matchValue order) := by
  let _ := graph_defined order
  let _ := index_defined order
  unfold matchValue
  definability

theorem matchValue_at_defined (source target : V) :
    ℒₛₑₜ-function₁[V] (matchValue order source target) :=
  Language.DefinableFunction₃.comp (hF := matchValue_defined order)
    (Language.DefinableFunction.const source) (Language.DefinableFunction.const target)
    (Language.DefinableFunction.projection 0)

theorem matchValue_mem {source target object : V}
    (sameDomain : domain order source = domain order target) (inside : object ∈ source) :
    matchValue order source target object ∈ target := by
  have member : matchValue order source target object ∈ range (graph order target) :=
    value_mem_range (bijection order target).function (sameDomain ▸ index_mem order inside)
  rw [(bijection order target).range_eq] at member
  exact member

theorem matchValue_index {source target object : V}
    (sameDomain : domain order source = domain order target) (inside : object ∈ source) :
    index order target (matchValue order source target object) = index order source object :=
  index_unique order
    (function_value_entry (bijection order target).function (sameDomain ▸ index_mem order inside))

theorem matchValue_of_index_eq {source target first second : V}
    (secondIn : second ∈ target) (sameIndex : index order source first = index order target second) :
    matchValue order source target first = second := by
  rw [matchValue,sameIndex,value_at_index order secondIn]

theorem matchValue_inverse {source target object : V}
    (sameDomain : domain order source = domain order target) (inside : object ∈ source) :
    matchValue order target source (matchValue order source target object) = object := by
  rw [matchValue,matchValue_index order sameDomain inside,value_at_index order inside]

noncomputable def matchGraph (source target : V) : V :=
  functionGraphOver source (matchValue order source target) (matchValue_at_defined order source target)

theorem matchGraph_entry {source target first second : V} :
    (⟨first,second⟩ₖ : V) ∈ matchGraph order source target ↔
      first ∈ source ∧ second = matchValue order source target first :=
  functionGraphOver_apply ..

theorem matchGraph_bijection {source target : V}
    (sameDomain : domain order source = domain order target) :
    Bijection source target (matchGraph order source target) := by
  have function : matchGraph order source target ∈ target ^ source :=
    functionGraphOver_function source target _ _ (fun _ inside => matchValue_mem order sameDomain inside)
  apply bijection_iff.mpr
  refine ⟨function,?_,mem_ext_iff.mpr fun object => ?_⟩
  · intro first second image one two
    obtain ⟨firstIn,firstValue⟩ := (matchGraph_entry order).mp one
    obtain ⟨secondIn,secondValue⟩ := (matchGraph_entry order).mp two
    have equalImages := firstValue.symm.trans secondValue
    have equalSources := congrArg (matchValue order target source) equalImages
    simpa only [matchValue_inverse order sameDomain firstIn,
      matchValue_inverse order sameDomain secondIn] using equalSources
  · constructor
    · intro inside
      obtain ⟨point,edge⟩ := mem_range_iff.mp inside
      exact (mem_of_mem_functions function edge).2
    · intro inside
      refine mem_range_iff.mpr ⟨matchValue order target source object,(matchGraph_entry order).mpr ⟨?_,?_⟩⟩
      · exact matchValue_mem order sameDomain.symm inside
      · exact (matchValue_inverse order sameDomain.symm inside).symm

end OpenTuring.SetTheory.Order.CanonicalEnumeration
