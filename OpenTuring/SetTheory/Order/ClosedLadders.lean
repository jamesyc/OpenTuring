module
public import OpenTuring.SetTheory.Order.ClosedPools
public import OpenTuring.SetTheory.Graphs.FunctionRestriction

/-! A definable ladder of internally closed pools.  Prefixes are actual
represented functions obtained by Replacement, not external sequences. -/
@[expose] public section

namespace OpenTuring.SetTheory.Order

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

structure ClosedLadder (order : DefinableGlobalWellOrder V) where
  level : V → V
  defined : ℒₛₑₜ-function₁[V] level
  closed : ∀ a : Ordinal V, ClosedPool order (level a)
  index : ∀ a : Ordinal V, SetTheory.succ (a : V) ∈ level a
  previous : ∀ a b : Ordinal V, b < a → level b ∈ level a

namespace ClosedLadder

variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order)

noncomputable def initialGraph (height : V) : V := functionGraphOver height ladder.level ladder.defined

theorem prefix_entry (height index output : V) :
    (⟨index, output⟩ₖ : V) ∈ ladder.initialGraph height ↔ index ∈ height ∧ output = ladder.level index :=
  functionGraphOver_apply height ladder.level ladder.defined index output

theorem prefix_function (height : V) :
    ladder.initialGraph height ∈ repl ladder.level ladder.defined height ^ height :=
  functionGraphOver_function height _ ladder.level ladder.defined
    (fun index member => (repl_spec ladder.defined).mpr ⟨index, member, rfl⟩)

theorem prefix_agrees {earlier later : V} (included : earlier ⊆ later) :
    ((ladder.initialGraph later) ↾ earlier) = ladder.initialGraph earlier := by
  apply mem_ext_iff.mpr
  intro pair
  constructor
  · intro restricted
    obtain ⟨entry, index, inEarlier, output, rfl⟩ := mem_restrict_iff.mp restricted
    obtain ⟨_, rfl⟩ := (ladder.prefix_entry later index output).mp entry
    exact (ladder.prefix_entry earlier index _).mpr ⟨inEarlier, rfl⟩
  · intro member
    obtain ⟨index, inEarlier, rfl⟩ :=
      (mem_functionGraphOver earlier ladder.level ladder.defined pair).mp member
    exact mem_restrict_iff.mpr
      ⟨(ladder.prefix_entry later index _).mpr ⟨included index inEarlier, rfl⟩,
        index, inEarlier, ladder.level index, rfl⟩

end ClosedLadder
end OpenTuring.SetTheory.Order
