/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Berkeley_279.Search.TreeData
public import OpenTuring.Calculus.CGB2.AxiomProgram.Blocks

/-! The axiom-generator token dictionary and its checked decoding from the concrete tree. -/

@[expose] public section

namespace Berkeley_279.Search.AxiomTokens

open OpenTuring.RegisterMachine (ProgramTree)
open Berkeley_279.Search.TreeData

open OpenTuring.Calculus.CGB2.AxiomProgram

/-- The concrete subtree recognized as each axiom token. -/
def atomTree : AxAtom → ProgramTree registerCount
  | .inc1 => .leaf (.inc ⟨1, by decide⟩)
  | .p0 => registerNode_59
  | .ph => registerNode_63
  | .pd => registerNode_69
  | .pa => registerNode_83
  | .opI => registerNode_75
  | .unpH => registerNode_79
  | .a7Head => registerNode_86
  | .aToT => registerNode_141
  | .gate => registerNode_148

def parseAxAtoms := ProgramTree.tokenize (recognizeAxAtom atomTree)

theorem parseAxAtoms_registerNode_164 : parseAxAtoms registerNode_164 = some axTokensGate := by
  decide +kernel

end Berkeley_279.Search.AxiomTokens
