module
public import OpenTuring.SetTheory.Supported.FreshMatches

/-! A finite-map invariant for a fresh copy over its fixed base.  The
range can meet the outside configuration only at that base. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def FreshOver (base outside graph : V) : Prop :=
  (∀ point ∈ base, (⟨point, point⟩ₖ : V) ∈ graph) ∧
  ∀ source target, (⟨source, target⟩ₖ : V) ∈ graph → source ∉ base → FreeFrom outside base target

theorem freshOver_defined : ℒₛₑₜ-relation₃[V] (FreshOver : V → V → V → Prop) := by
  let _ := freeFrom_defined (V := V)
  unfold FreshOver
  definability

theorem FreeFrom.rebase {outside old base target : V} (free : FreeFrom outside old target)
    (rangeBound : ∀ point ∈ outside, point ∈ old → point ∈ base) : FreeFrom outside base target :=
  ⟨free.1, fun point inside notBase => free.2 point inside (fun member => notBase (rangeBound point inside member))⟩

namespace FreshOver

theorem identity (base outside : V) : FreshOver base outside (SetTheory.identity base) := by
  refine ⟨fun point member => kpair_mem_identity_iff.mpr ⟨member, rfl⟩, ?_⟩
  intro source target entry notBase
  exact (notBase (kpair_mem_identity_iff.mp entry).1).elim

theorem base_in_domain {base outside graph : V} (fresh : FreshOver base outside graph) : base ⊆ domain graph :=
  fun point member => mem_domain_of_kpair_mem (fresh.1 point member)

theorem range_inter {base outside graph : V} (fresh : FreshOver base outside graph)
    (function : IsFunction graph) : ∀ point ∈ outside, point ∈ range graph → point ∈ base := by
  let _ := function
  intro point outsideIn rangeIn
  obtain ⟨source, entry⟩ := mem_range_iff.mp rangeIn
  by_cases sourceIn : source ∈ base
  · have same : source = point := (value_of_entry (fresh.1 source sourceIn)).symm.trans (value_of_entry entry)
    exact same ▸ sourceIn
  · exact ((fresh.2 source point entry sourceIn).1 outsideIn).elim

theorem insert {base outside graph source target : V} (fresh : FreshOver base outside graph)
    (targetFree : FreeFrom outside base target) :
    FreshOver base outside (Insert.insert (⟨source, target⟩ₖ : V) graph) := by
  refine ⟨fun point member => mem_insert.mpr (.inr (fresh.1 point member)), ?_⟩
  intro a b entry notBase
  rcases mem_insert.mp entry with same | old
  · obtain ⟨rfl, rfl⟩ := kpair_inj same
    exact targetFree
  · exact fresh.2 a b old notBase

end FreshOver

end OpenTuring.SetTheory.Supported
