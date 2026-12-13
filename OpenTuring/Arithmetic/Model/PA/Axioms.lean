/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Arithmetic.Model.Theory

/-! Full Peano arithmetic is the specialization admitting every induction formula. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Model
open _root_.FirstOrder _root_.FirstOrder.Language

/-- Elementary arithmetic laws together with induction for every first-order formula. -/
def PA : L_arith.Theory := withInduction (fun _ _ => True)

end OpenTuring.Arithmetic.Model
