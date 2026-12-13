/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OpenTuring.Machine.Binary.Transition

@[expose] public section
namespace OpenTuring.Machine.Binary.Terminal

/-- A checked row writes and moves, then enters the optional control state.
- `write`: symbol written to the current tape cell (`false` = `0`, `true` = `1`).
- `dir`: head movement direction (`L` or `R`).
- `next`: `some q` to continue in state `q : Fin N`, or `none` to enter `HALT`
  (the `HALT` state is not counted among the `N` states). -/
structure Transition (N : Nat) : Type where
  write : Bool
  dir : Direction
  next : Option (Fin N)
  deriving DecidableEq

namespace Transition

/-- Non-halting transition writing `write`, moving `dir`, and entering state `next`. -/
abbrev go {N : Nat} (write : Bool) (dir : Direction) (next : Fin N) : Transition N :=
  ⟨write, dir, some next⟩

/-- Halting transition (defaults to canonical `bbchallenge` `1RZ`). -/
abbrev halt {N : Nat} (write : Bool := true) (dir : Direction := .right) : Transition N :=
  ⟨write, dir, none⟩

end Transition

/-- Standard 2-symbol, 1-tape Busy Beaver Turing machine with `N` non-halting states (`Fin N`). -/
structure TM (N : Nat) : Type where
  trans : Fin N → Bool → Transition N

end OpenTuring.Machine.Binary.Terminal
