module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
public import OpenTuring.ClassicalProof.CGB2Iso
public import OpenTuring.Theory.ZF.ORear.FromZF.Result
public import OpenTuring.Theory.ZF.ORear.ToZF.Result

/-! Equiconsistency by the well-founded-part and bisimulation interpretations. -/

@[expose] public section

namespace OpenTuring.Theory.ZF.ORear

open OpenTuring.Calculus.ORear OpenTuring.ClassicalProof.Named

/-- The two syntactic interpretations transport refutations in both directions. -/
theorem cgb2Inconsistent_iff_zfInconsistent : CGB2Inconsistent ↔ ZFInconsistent :=
  ⟨zfInconsistent_of_cgb2Inconsistent, cgb2Inconsistent_of_zfInconsistent⟩

/-- The same refutation equivalence for the operand order used by the interpreter. -/
theorem nativeInconsistent_iff_zfInconsistent :
    OpenTuring.Calculus.CGB2.CGB2Inconsistent ↔ ZFInconsistent :=
  OpenTuring.ClassicalProof.CGB2Iso.cGB2Inconsistent_iff.trans cgb2Inconsistent_iff_zfInconsistent

end OpenTuring.Theory.ZF.ORear
