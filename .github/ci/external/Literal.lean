module
public import OpenTuring.Machine.Binary.Terminal.Execution

set_option warningAsError true

@[expose] public section

namespace FutureConsumer
open OpenTuring.Machine.Binary.Terminal

-- Row order is A0, A1, B0, B1; the terminal row erases the original mark.
-- No library code knows these rows, this machine's name or its intended use.
def literal : TM 2 where
  trans q bit :=
    if q = 0 then
      if bit then .halt false .left else .go true .right 1
    else
      if bit then .go false .right 1 else .go true .left 0

theorem nativeStops : (literal.steps 3 Config.init).state = none := rfl

theorem beforeStop : ¬ ∃ k ≤ 2, (literal.steps k Config.init).state = none := by
  rintro ⟨k, hk, h⟩
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl <;> contradiction

-- Keep the last write and move observable, not just the terminal state.
theorem nativeOutput : (literal.steps 3 Config.init).head = -1 ∧
    (literal.steps 3 Config.init).tape 0 = false ∧
    (literal.steps 3 Config.init).tape 1 = true :=
  ⟨rfl, rfl, rfl⟩

end FutureConsumer
