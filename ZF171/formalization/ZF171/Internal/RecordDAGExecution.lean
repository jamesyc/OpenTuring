/-
Copyright (c) 2026 Google LLC. All rights reserved.
Adapted under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import ZF171.VM.TreeResolution
public import ZF171.VM.RegisterPlacement

public import OpenTuring.RegisterMachine.ModelTree
public import OpenTuring.Arithmetic.Model.Curried
/-! Specialization of DAG arithmetic execution to the checked ZF171 program. -/

@[expose] public section

namespace ZF171.Internal
open OpenTuring.Arithmetic.Model OpenTuring.RegisterMachine.ModelReachability OpenTuring.FirstOrder
open OpenTuring.Calculus.CGB2

open OpenTuring.RegisterMachine (ProgramTree)
open ZF171.VM.TreeData

open FirstOrder FirstOrder.Language

abbrev SubExecA (A : Type) [L_arith.Structure A] :=
  OpenTuring.RegisterMachine.ModelTree.SubExecA registerDAG (fun _ => .halt) A

abbrev subExecA_inc {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) :=
  @OpenTuring.RegisterMachine.ModelTree.subExecA_inc registerCount A _ registerDAG (fun _ => .halt) hPA registerDAG_wellFormed

abbrev subExecA_decZero {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) :=
  @OpenTuring.RegisterMachine.ModelTree.subExecA_decZero registerCount A _ registerDAG (fun _ => .halt) hPA registerDAG_wellFormed registerDAG_depths

abbrev subExecA_decSucc {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) :=
  @OpenTuring.RegisterMachine.ModelTree.subExecA_decSucc registerCount A _ registerDAG (fun _ => .halt) hPA registerDAG_wellFormed registerDAG_depths

abbrev subExecA_clrDec {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) :=
  @OpenTuring.RegisterMachine.ModelTree.subExecA_clrDec registerCount A _ registerDAG (fun _ => .halt) hPA registerDAG_wellFormed

abbrev subExecA_breakTo {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) :=
  @OpenTuring.RegisterMachine.ModelTree.subExecA_breakTo registerCount A _ registerDAG (fun _ => .halt) hPA registerDAG_wellFormed

abbrev subExecA_continueTo {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) :=
  @OpenTuring.RegisterMachine.ModelTree.subExecA_continueTo registerCount A _ registerDAG (fun _ => .halt) hPA registerDAG_wellFormed

abbrev subExecA_incContinue {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) :=
  @OpenTuring.RegisterMachine.ModelTree.subExecA_incContinue registerCount A _ registerDAG (fun _ => .halt) hPA registerDAG_wellFormed

abbrev subExecA_incBreak {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) :=
  @OpenTuring.RegisterMachine.ModelTree.subExecA_incBreak registerCount A _ registerDAG (fun _ => .halt) hPA registerDAG_wellFormed

abbrev subExecA_halt {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) :=
  @OpenTuring.RegisterMachine.ModelTree.subExecA_halt registerCount A _ registerDAG (fun _ => .halt) hPA registerDAG_wellFormed

abbrev subExecA_nodeLeftHalt {A : Type} [L_arith.Structure A] :=
  @OpenTuring.RegisterMachine.ModelTree.subExecA_nodeLeftHalt registerCount A _ registerDAG (fun _ => .halt)

abbrev subExecA_nodeLeftBrk1 {A : Type} [L_arith.Structure A] :=
  @OpenTuring.RegisterMachine.ModelTree.subExecA_nodeLeftBrk1 registerCount A _ registerDAG (fun _ => .halt)

abbrev subExecA_nodeLeftBrkSucc {A : Type} [L_arith.Structure A] :=
  @OpenTuring.RegisterMachine.ModelTree.subExecA_nodeLeftBrkSucc registerCount A _ registerDAG (fun _ => .halt)

abbrev subExecA_nodeLeftCont {A : Type} [L_arith.Structure A] :=
  @OpenTuring.RegisterMachine.ModelTree.subExecA_nodeLeftCont registerCount A _ registerDAG (fun _ => .halt)

abbrev subExecA_nodeSeqHalt {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) :=
  @OpenTuring.RegisterMachine.ModelTree.subExecA_nodeSeqHalt registerCount A _ registerDAG (fun _ => .halt) hPA registerDAG_wellFormed

abbrev subExecA_nodeSeqNorm {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) :=
  @OpenTuring.RegisterMachine.ModelTree.subExecA_nodeSeqNorm registerCount A _ registerDAG (fun _ => .halt) hPA registerDAG_wellFormed

abbrev subExecA_nodeSeqBrk {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) :=
  @OpenTuring.RegisterMachine.ModelTree.subExecA_nodeSeqBrk registerCount A _ registerDAG (fun _ => .halt) hPA registerDAG_wellFormed

abbrev subExecA_nodeSeqContEsc {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) :=
  @OpenTuring.RegisterMachine.ModelTree.subExecA_nodeSeqContEsc registerCount A _ registerDAG (fun _ => .halt) hPA registerDAG_wellFormed

abbrev subExecA_nodeSeqContLoop {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) :=
  @OpenTuring.RegisterMachine.ModelTree.subExecA_nodeSeqContLoop registerCount A _ registerDAG (fun _ => .halt) hPA registerDAG_wellFormed

abbrev subExecA_decCont1_zero {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) :=
  @OpenTuring.RegisterMachine.ModelTree.subExecA_decCont1_zero registerCount A _ registerDAG (fun _ => .halt) hPA registerDAG_wellFormed (registerDAG_instruction id)

abbrev subExecA_decCont1_succ {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) :=
  @OpenTuring.RegisterMachine.ModelTree.subExecA_decCont1_succ registerCount A _ registerDAG (fun _ => .halt) hPA registerDAG_wellFormed (registerDAG_instruction id)

abbrev subExecA_nodeSeqContBrk1 {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) :=
  @OpenTuring.RegisterMachine.ModelTree.subExecA_nodeSeqContBrk1 registerCount A _ registerDAG (fun _ => .halt) hPA registerDAG_wellFormed

abbrev subExecA_nodeSeqContBrkEsc {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) :=
  @OpenTuring.RegisterMachine.ModelTree.subExecA_nodeSeqContBrkEsc registerCount A _ registerDAG (fun _ => .halt) hPA registerDAG_wellFormed

end ZF171.Internal
