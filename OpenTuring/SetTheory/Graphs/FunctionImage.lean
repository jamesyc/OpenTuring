module
public import OpenTuring.SetTheory.Graphs.FunctionFamilies

/-! The exact image of a represented definable function. -/
@[expose] public section

namespace OpenTuring.SetTheory.Graphs

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem range_functionGraphOver (A : V) (f : V → V) (defined : ℒₛₑₜ-function₁[V] f) :
    range (functionGraphOver A f defined) = repl f defined A := by
  apply mem_ext_iff.mpr
  intro y
  rw [mem_range_iff, repl_spec]
  constructor
  · rintro ⟨x, edge⟩
    obtain ⟨inside, same⟩ := (functionGraphOver_apply A f defined x y).mp edge
    exact ⟨x, inside, same⟩
  · rintro ⟨x, inside, same⟩
    exact ⟨x, (functionGraphOver_apply A f defined x y).mpr ⟨inside, same⟩⟩

end OpenTuring.SetTheory.Graphs
