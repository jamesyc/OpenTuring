/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.ClassicalProof.Arithmetic.Models
public import OpenTuring.ClassicalProof.Arithmetic.ModelTheory
public import OpenTuring.Arithmetic.Model.PA.Coding

/-! Read the nominal arithmetic carrier as a first-order PA model with the same arithmetic
operations and sequence coding. -/

@[expose] public section

namespace OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.FirstOrder

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Arithmetic.Model
open OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.ClassicalProof.Arithmetic.Translation

/-! ## Numeral and pairing dictionaries -/

section ModelBridge

variable {M : Type*} [PAStructure M] [PAModel M]

/-- `pairC x y = cPairA y x = mPair y x`. -/
theorem pairC_pam_eq (x y : PAM M) : pairC (PAM M) x y = mPair y x :=
  cPairA_pam_eq y x

end ModelBridge

end OpenTuring.ClassicalProof.Arithmetic.Internal
