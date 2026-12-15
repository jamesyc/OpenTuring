/-
Copyright (c) 2026 James Chang
Copyright 2026 Google LLC

Use of this source code is governed by an MIT-style
license that can be found in the LICENSE file or at
https://opensource.org/licenses/MIT.

SPDX-License-Identifier: MIT

-/
module

public import OpenTuring.Machine.Binary.Transition

/-! The type of unary transition rows, independent of tape and replay. -/

@[expose] public section
namespace OpenTuring.RegisterMachine.UnaryProtocol

/-- A transition can move into an explicit terminal state. Replay then stutters
at that terminal configuration. -/
abbrev Rows (Q : Type) := Q → Bool → OpenTuring.Machine.Binary.Action (Option Q)

end OpenTuring.RegisterMachine.UnaryProtocol
