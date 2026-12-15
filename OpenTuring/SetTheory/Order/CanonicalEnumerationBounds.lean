module
public import OpenTuring.SetTheory.Order.CanonicalEnumeration

/-! A uniform represented bound for indices of canonically enumerated
sets injecting into a specified set. The bound is constructed by Replacement
from represented predecessor segments; it is independent of the enumeration
or of any later tower containing the enumerated set. -/
@[expose] public section
namespace OpenTuring.SetTheory.Order
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

namespace DefinableGlobalWellOrder
variable (order : DefinableGlobalWellOrder V)

theorem inclusiveSegment_defined :
    ℒₛₑₜ-function₁[V] (fun set : V => insert set (order.segment set)) := by
  let _ := order.segment_defined
  definability

noncomputable def subsetPredecessorBound (upper : V) : V :=
  ⋃ˢ ⋃ˢ repl (fun set : V => insert set (order.segment set))
    (inclusiveSegment_defined order) (℘ upper)

theorem subsetPredecessorBound_defined : ℒₛₑₜ-function₁[V] order.subsetPredecessorBound := by
  let _ := inclusiveSegment_defined order
  unfold subsetPredecessorBound
  definability

theorem subsetPredecessorBound_contains {upper subset candidate : V}
    (included : subset ⊆ upper) (before : candidate = subset ∨ order.relation candidate subset) :
    candidate ⊆ order.subsetPredecessorBound upper := by
  intro point inside
  apply mem_sUnion_iff.mpr
  refine ⟨candidate,mem_sUnion_iff.mpr ?_,inside⟩
  refine ⟨insert subset (order.segment subset),
    (repl_spec (inclusiveSegment_defined order)).mpr ⟨subset,by simpa using included,rfl⟩,?_⟩
  exact mem_insert.mpr (before.imp id ((order.segment_spec _ _).mpr))

end DefinableGlobalWellOrder

namespace CanonicalEnumeration
variable (order : DefinableGlobalWellOrder V)

theorem domain_bounded_of_injection {target upper : V} (injection : target ≤# upper) :
    domain order target ⊆ order.subsetPredecessorBound upper := by
  obtain ⟨map,function,injective⟩ := injection
  let _ := IsFunction.of_mem function
  have enumerates : Bijection target (range map) map := by
    apply bijection_iff.mpr
    refine ⟨?_,injective,rfl⟩
    simpa only [domain_eq_of_mem_function function] using IsFunction.mem_function map
  have rangeIncluded : range map ⊆ upper := by
    intro point inside
    obtain ⟨source,edge⟩ := mem_range_iff.mp inside
    exact (mem_of_mem_functions function edge).2
  exact order.subsetPredecessorBound_contains rangeIncluded (domain_minimal order enumerates.reverse)

theorem index_bounded_of_injection {target upper object : V}
    (injection : target ≤# upper) (inside : object ∈ target) :
    index order target object ∈ order.subsetPredecessorBound upper :=
  domain_bounded_of_injection order injection _ (index_mem order inside)

end CanonicalEnumeration
end OpenTuring.SetTheory.Order
