/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Theory.ZF.ORear.Internal.Hull.LiftBasicSets
public import OpenTuring.Theory.ZF.ORear.BasicSets.Collection

/-! Fixed proof-producing kit for the arithmetic consumer. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.Internal.Hull

/-- Use the schematic derivations even on pure inputs, keeping the witness
tree and its variable bound independent of the ordinary kit adapter. -/
def basicSetsKitP : BasicSetsKitP :=
  basicSetsKitWith basicSetsKit sepStmt repStmt

end OpenTuring.Theory.ZF.ORear.Internal.Hull
