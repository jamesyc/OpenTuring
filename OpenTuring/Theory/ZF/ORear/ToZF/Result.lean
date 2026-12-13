module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
public import OpenTuring.Theory.ZF.ORear.BasicSets.Collection
public import OpenTuring.Theory.ZF.ORear.Stages.Laws
public import OpenTuring.Theory.ZF.ORear.Hull.Laws
public import OpenTuring.Theory.ZF.ORear.ToZF.Interpretation

/-!
# Direction 2 Entry (`C_NEQ + G_B2`: `CGB2Inconsistent → ZFInconsistent`)
(`OpenTuring.Theory.ZF.ORear.ToZF.Result`)

Instantiates `zfInconsistent_of_cgb2Inconsistent_of_kits` with `basicSetsKit`,
`stagesKit basicSetsKit`, and `hullWF basicSetsKit (stagesKit basicSetsKit)`.
Constructive: `permitted_axioms ⊆ ["propext", "Quot.sound"]`.
-/

@[expose] public section

namespace OpenTuring.Theory.ZF.ORear

open OpenTuring.ClassicalProof.Named OpenTuring.Calculus.ORear


/-- **Direction 2**: `CGB2Inconsistent → ZFInconsistent`. -/
theorem zfInconsistent_of_cgb2Inconsistent :
    CGB2Inconsistent → ZFInconsistent :=
  let kS := stagesKit basicSetsKit
  zfInconsistent_of_cgb2Inconsistent_of_kits basicSetsKit kS (hullWF basicSetsKit kS)

end OpenTuring.Theory.ZF.ORear
