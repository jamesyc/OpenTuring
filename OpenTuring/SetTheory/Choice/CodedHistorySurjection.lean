module
public import Foundation.FirstOrder.SetTheory.BST.BST
public import Foundation.FirstOrder.SetTheory.Basic.Misc
public import Foundation.FirstOrder.SetTheory.Basic.Model
public import Foundation.FirstOrder.SetTheory.FunctionSet
public import OpenTuring.SetTheory.Coding.AssignmentCode
public import OpenTuring.SetTheory.Coding.SetAssignments
public import OpenTuring.SetTheory.Graphs.DefinableGraphs
public import OpenTuring.SetTheory.Choice.OrdinalHistories
public import OpenTuring.SetTheory.Graphs.FunctionFamilies
public import Init.Core
public import Init.Prelude
public import OpenTuring.SetTheory.Rank.FoundationSemantics

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.OrdinalChoice

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (At_definable at_iff_mem_kpair)

open OpenTuring.SetTheory.Graphs (historySpace mem_historySpace)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

private theorem compose_prefix (f g A : V) :
    SetTheory.restrict (SetTheory.compose f g) A = SetTheory.compose (f ↾ A) g := by
  apply mem_ext_iff.mpr
  intro p
  constructor
  · intro found
    obtain ⟨entry, x, hx, z, rfl⟩ := mem_restrict_iff.mp found
    obtain ⟨b, first, last⟩ := kpair_mem_compose_iff.mp entry
    exact kpair_mem_compose_iff.mpr ⟨b, kpair_mem_restrict_iff.mpr ⟨first, hx⟩, last⟩
  · intro found
    obtain ⟨x, y, z, first, last, rfl⟩ := mem_compose_iff.mp found
    obtain ⟨outer, hx⟩ := kpair_mem_restrict_iff.mp first
    exact kpair_mem_restrict_iff.mpr ⟨mem_compose_iff.mpr ⟨x, y, z, outer, last, rfl⟩, hx⟩

/-- History-dependent choice transfers along a surjection. Project the
entire prefix before asking for the next value. -/
theorem HistoryChoiceOn.of_surjection {height X Y p : V}
    (choice : HistoryChoiceOn height X) (map : p ∈ Y ^ X) (onto : range p = Y) :
    HistoryChoiceOn height Y := by
  intro r populated total
  obtain ⟨y, inY⟩ := populated.nonempty
  obtain ⟨x, entry⟩ := mem_range_iff.mp (onto.symm ▸ inY)
  have xNonempty : IsNonempty X := ⟨x, (mem_of_mem_functions map entry).1⟩
  let histories := historySpace height X
  let rule (f a : V) := ∃ y : V, (⟨a, y⟩ₖ : V) ∈ p ∧ At E r (SetTheory.compose f p) y
  have defined : ℒₛₑₜ-relation[V] rule := by
    have compose := (OpenTuring.SetTheory.Graphs.compose_defines (V := V)).to_definable
    have edges := At_definable (V := V)
    unfold rule
    definability
  let lifted := OpenTuring.SetTheory.Graphs.boundedRelationGraph histories X rule defined
  have reads (f a : V) : At E lifted f a ↔ f ∈ histories ∧ a ∈ X ∧ rule f a :=
    (at_iff_mem_kpair _ _ _).trans OpenTuring.SetTheory.Graphs.boundedRelationGraph_reads
  have extension (α : V) (before : α ∈ height) (f : V) (fn : f ∈ X ^ α) :
      ∃ a ∈ X, At E lifted f a := by
    obtain ⟨y, hy, edge⟩ := total α before (SetTheory.compose f p) (compose_function fn map)
    obtain ⟨a, assigns⟩ := mem_range_iff.mp (onto.symm ▸ hy)
    have inX := (mem_of_mem_functions map assigns).1
    exact ⟨a, inX, (reads f a).mpr ⟨mem_historySpace.mpr ⟨α, before, fn⟩, inX, y, assigns, edge⟩⟩
  obtain ⟨f, fn, branch⟩ := choice lifted xNonempty extension
  refine ⟨SetTheory.compose f p, compose_function fn map, fun α before y edge => ?_⟩
  obtain ⟨b, first, last⟩ := kpair_mem_compose_iff.mp ((at_iff_mem_kpair _ _ _).mp edge)
  obtain ⟨value, picked, law⟩ := ((reads (f ↾ α) b).mp
    (branch α before b ((at_iff_mem_kpair _ _ _).mpr first))).2.2
  letI := IsFunction.of_mem map
  have eq := IsFunction.unique picked last
  rw [compose_prefix]
  exact eq ▸ law

end OpenTuring.SetTheory.OrdinalChoice
