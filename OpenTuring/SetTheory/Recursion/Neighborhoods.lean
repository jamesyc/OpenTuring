module
public import OpenTuring.SetTheory.Recursion.OffsetTables
public import OpenTuring.SetTheory.Recursion.NaturalWindows
public import OpenTuring.SetTheory.Graphs.FunctionGraphValues

/-! An actual represented graph of the available levels near a placement
position. Slot i records the offset at position i of a fixed finite list.
Unavailable offsets have no domain entry. In particular, the list
[-5,-4,-3,-2,-1,0,1,2,3] has center slot 5 and has exactly the required
nine-slot interface for local typed selectors. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.Neighborhoods
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
open NaturalOffsets

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def slots (offsets : List Int) (placement center : V) : V :=
  sep (offsets.length : V)
    (fun slot => OffsetTables.lookup offsets slot center ∈ lh placement)
    (by let _ := OffsetTables.lookup_defined (V := V) offsets; definability)

theorem mem_slots (offsets : List Int) (placement center slot : V) :
    slot ∈ slots offsets placement center ↔
      slot ∈ (offsets.length : V) ∧ OffsetTables.lookup offsets slot center ∈ lh placement :=
  mem_sep_iff

theorem slots_defined (offsets : List Int) : ℒₛₑₜ-function₂[V] (slots offsets) := by
  let _ := OffsetTables.lookup_defined (V := V) offsets
  have encoded : ℒₛₑₜ-relation₃[V] (fun output placement center =>
      ∀ slot, slot ∈ output ↔ slot ∈ (offsets.length : V) ∧
        OffsetTables.lookup offsets slot center ∈ lh placement) := by definability
  apply encoded.of_iff
  intro inputs
  change inputs 0 = slots offsets (inputs 1) (inputs 2) ↔ _
  exact mem_ext_iff.trans (by simp only [mem_slots])

theorem reads_defined (offsets : List Int) (placement center : V) :
    ℒₛₑₜ-function₁[V] (fun slot => znth placement (OffsetTables.lookup offsets slot center)) := by
  let _ := OffsetTables.lookup_defined (V := V) offsets
  definability

noncomputable def graph (offsets : List Int) (placement center : V) : V :=
  functionGraphOver (slots offsets placement center)
    (fun slot => znth placement (OffsetTables.lookup offsets slot center))
    (reads_defined offsets placement center)

theorem mem_graph (offsets : List Int) (placement center pair : V) :
    pair ∈ graph offsets placement center ↔
      ∃ slot ∈ (offsets.length : V), OffsetTables.lookup offsets slot center ∈ lh placement ∧
        pair = (⟨slot,znth placement (OffsetTables.lookup offsets slot center)⟩ₖ : V) := by
  rw [graph,mem_functionGraphOver]
  simp only [mem_slots,and_assoc]

theorem graph_defined (offsets : List Int) : ℒₛₑₜ-function₂[V] (graph offsets) := by
  let _ := OffsetTables.lookup_defined (V := V) offsets
  have encoded : ℒₛₑₜ-relation₃[V] (fun output placement center =>
      ∀ pair, pair ∈ output ↔ ∃ slot ∈ (offsets.length : V),
        OffsetTables.lookup offsets slot center ∈ lh placement ∧
          pair = (⟨slot,znth placement (OffsetTables.lookup offsets slot center)⟩ₖ : V)) := by
    definability
  apply encoded.of_iff
  intro inputs
  change inputs 0 = graph offsets (inputs 1) (inputs 2) ↔ _
  exact mem_ext_iff.trans (by simp only [mem_graph])

theorem graph_isFunction (offsets : List Int) (placement center : V) :
    IsFunction (graph offsets placement center) := functionGraphOver_isFunction _ _ _

theorem graph_entry (offsets : List Int) (placement center level : V) (slot : Fin offsets.length) :
    (⟨(slot.val : V),level⟩ₖ : V) ∈ graph offsets placement center ↔
      shift (offsets.get slot) center ∈ lh placement ∧
        level = znth placement (shift (offsets.get slot) center) := by
  rw [graph,functionGraphOver_apply,mem_slots,OffsetTables.lookup_value]
  simp only [OpenTuring.OmegaInterpretation.ofNat_mem_of_lt slot.isLt,true_and]

theorem graph_domain (offsets : List Int) (placement center : V) (slot : Fin offsets.length) :
    (slot.val : V) ∈ domain (graph offsets placement center) ↔
      shift (offsets.get slot) center ∈ lh placement := by
  rw [mem_domain_iff]
  simp only [graph_entry,exists_eq_right]

theorem graph_value (offsets : List Int) (placement center : V) (slot : Fin offsets.length)
    (available : shift (offsets.get slot) center ∈ lh placement) :
    value (graph offsets placement center) (slot.val : V) =
      znth placement (shift (offsets.get slot) center) := by
  let _ := graph_isFunction offsets placement center
  exact value_of_entry ((graph_entry offsets placement center _ slot).mpr ⟨available,rfl⟩)

open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open scoped FFL.FirstOrder.Arithmetic
local notation "N" => arithmeticTranslation.Model V

theorem graph_agrees (offsets : List Int) {left right : V} {radius center other : N}
    (agreement : NaturalWindows.Agree left right radius center other)
    (bounded : ∀ slot : Fin offsets.length, ((offsets.get slot).natAbs : N) ≤ radius) :
    graph offsets left center.val = graph offsets right other.val := by
  apply mem_ext_iff.mpr
  intro pair
  rw [mem_graph,mem_graph]
  constructor
  · rintro ⟨slot,slotIn,_available,same⟩
    obtain ⟨index,rfl⟩ := OpenTuring.OmegaInterpretation.mem_ofNat_iff.mp slotIn
    have entries := agreement.shift_entries (bounded index)
    simp only [OffsetTables.lookup_value] at same
    refine ⟨(index.val : V),slotIn,?_,?_⟩
    · simpa only [OffsetTables.lookup_value] using entries.2.1
    · rw [OffsetTables.lookup_value]
      exact same.trans (congrArg (fun level => (⟨(index.val : V),level⟩ₖ : V)) entries.2.2)
  · rintro ⟨slot,slotIn,_available,same⟩
    obtain ⟨index,rfl⟩ := OpenTuring.OmegaInterpretation.mem_ofNat_iff.mp slotIn
    have entries := agreement.shift_entries (bounded index)
    simp only [OffsetTables.lookup_value] at same
    refine ⟨(index.val : V),slotIn,?_,?_⟩
    · simpa only [OffsetTables.lookup_value] using entries.1
    · rw [OffsetTables.lookup_value]
      exact same.trans (congrArg (fun level => (⟨(index.val : V),level⟩ₖ : V)) entries.2.2.symm)

end OpenTuring.SetTheory.Recursion.Neighborhoods
