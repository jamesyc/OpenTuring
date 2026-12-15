/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.Theory.ZF.ORear.Hull.Schema.WitnessHull
public import OpenTuring.Theory.ZF.ORear.Internal.Hull.Stages

/-! The fixed predicate-bearing proof tree used by the arithmetic interpretation.
The reusable hull proof above this adapter has no concrete stage kit dependency. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.Internal.Hull

/-! ## Closed Schematic Hull Witness `d_hull0` (`K₀ = 200, ψ₀ = .pred 0 [190, 191]`) -/

def k0 : Nat := 200
def d0 : Nat := 190
def h0 : Nat := 191
def C0 : Nat := 192
def u0 : Nat := 193
def p0 : Nat := 194
def w0 : Nat := 195
def psi0 : FOFormulaP := .pred 0 [d0, h0]

def d_hull0 : NDP ZFAxP [fWFP k0 h0]
    (.ex C0 (.and (fWFP k0 C0) (.and (hullClosP k0 psi0 d0 h0 C0 u0 p0 w0)
      (hullSeedP k0 psi0 d0 C0 w0)))) :=
  hullWF basicSetsKitP (stagesKitP basicSetsKitP) [fWFP k0 h0] k0 psi0 d0 h0 C0 u0 p0 w0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    NDP.hyp0

theorem d_hull0_predLenOK : d_hull0.predLenOK = true := NDP.predLenOK_always d_hull0

end OpenTuring.Theory.ZF.ORear.Internal.Hull
