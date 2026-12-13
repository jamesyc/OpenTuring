module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
public import OpenTuring.Theory.ZF.ORear.SetPredicate.Schemas
public import OpenTuring.Theory.ZF.ORear.Bisimulation.Laws
public import OpenTuring.Theory.ZF.ORear.FromZF.Interpretation

/-!
# Direction 1 Entry (`ZFInconsistent → CGB2Inconsistent`) (`OpenTuring.Theory.ZF.ORear.FromZF.Result`)

Instantiates `cgb2Inconsistent_of_zfInconsistent_of_kits` with `SOps.sOpsKit` and
`bisimKit SOps.sOpsKit`. Constructive: `permitted_axioms ⊆ ["propext", "Quot.sound"]`.
-/

@[expose] public section

namespace OpenTuring.Theory.ZF.ORear

open OpenTuring.ClassicalProof.Named OpenTuring.Calculus.ORear

/-- **Direction 1**: `OpenTuring.Calculus.ORear.ZFInconsistent → CGB2Inconsistent`. -/
theorem cgb2Inconsistent_of_zfInconsistent :
    OpenTuring.Calculus.ORear.ZFInconsistent → CGB2Inconsistent :=
  cgb2Inconsistent_of_zfInconsistent_of_kits SOps.sOpsKit (bisimKit SOps.sOpsKit)

end OpenTuring.Theory.ZF.ORear
