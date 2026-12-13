/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.Calculus.CGB2.AxiomProgram.Blocks
public import OpenTuring.Calculus.CGB2.Codes

/-! Symbolic AX evaluation, independent of physical register execution.
Named block boundaries prevent repeated expansion of large formula codes. -/

open OpenTuring.Encoding.Pairing

@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace OpenTuring.Calculus.CGB2.AxiomProgram
open OpenTuring.RegisterMachine (ProgramTree)
open OpenTuring.Calculus.CGB2


abbrev natAxOps : AxOps Nat :=
  ⟨0, (· + 1), Nat.add, Cantor.unpairLeft, Cantor.unpairRight, cI⟩


private theorem execute_append_normal (xs ys : List AxAtom)
    (live : xs.all (· != .gate) = true) (s mid : AxState Nat) (res : ProgramTree.Exit × AxState Nat)
    (hx : execute natAxOps xs s = some (.norm, mid)) (hy : execute natAxOps ys mid = some res) :
    execute natAxOps (xs ++ ys) s = some res := by
  rw [execute_append natAxOps xs ys live, hx]
  exact hy

/-! The axiom instruction sequence is decoded in short straight-line blocks.
Name the register values at each block boundary so checking one block does
not expand the preceding blocks' proof terms. -/
namespace AxiomRun

private structure Inputs where
  np : Nat
  t : Nat
  w : Nat
  a : Nat
  d : Nat
  h : Nat
  pl : Nat

private def p1 (v : Inputs) := Cantor.unpair v.pl
private def p2 (v : Inputs) := Cantor.unpair (p1 v).2
private def d2 (v : Inputs) := v.d + (p2 v).1
private def h2 (v : Inputs) := v.h + (p1 v).1
private def stk1 (v : Inputs) := [cQ v.d v.h, v.t]
private def stk2 (v : Inputs) := cAxA7 v.a (d2 v) (h2 v) v.d :: (stk1 v)
private def stk3 (v : Inputs) := cAxA2 (d2 v) (h2 v) :: (stk2 v)
private def stk4 (v : Inputs) := cAxA5' v.a (d2 v) (h2 v) :: (stk3 v)
private def stk5 (v : Inputs) := cAxA16 v.a (d2 v) (h2 v) :: (stk4 v)
private def a16l (v : Inputs) := cQ (h2 v) (cI (cI (cQ (h2 v) v.a) cF) (d2 v))
private def vmq (v : Inputs) := cVMQ v.a (d2 v) (h2 v)
private def a3q (v : Inputs) := cQ v.a (cI (cM v.a (h2 v)) (cM v.a (d2 v)))
private def a34p (v : Inputs) := cI (a3q v) (cI (cQ v.a (cI (cM (h2 v) v.a) (cM (d2 v) v.a))) cF)
private def a34q (v : Inputs) := cA34Q v.a (d2 v) (h2 v)
private def hb (v : Inputs) := cHB v.a (h2 v)
private def subq (v : Inputs) := cSubQ v.a (d2 v) (h2 v)
private def hs (v : Inputs) := cHS v.a (d2 v) (h2 v)
private def s0 (v : Inputs) : AxState Nat :=
  ⟨v.np, v.t, [], v.w, v.a, v.d, v.h, 0, 0, v.pl⟩
/-- Common post-operand frame; individual blocks change only formula and stack. -/
private def frame (v : Inputs) (formula : Nat) (stack : List Nat) : AxState Nat :=
  ⟨v.np, formula, stack, v.w, v.a, d2 v, h2 v, 0, 0, (p2 v).2⟩

private def s1 (v : Inputs) : AxState Nat := frame v (cAxA7 v.a (d2 v) (h2 v) v.d) (stk1 v)
private def s2 (v : Inputs) : AxState Nat := frame v (cAxA2 (d2 v) (h2 v)) (stk2 v)
private def s3 (v : Inputs) : AxState Nat := frame v (cAxA5' v.a (d2 v) (h2 v)) (stk3 v)
private def s4a (v : Inputs) : AxState Nat := frame v (a16l v) (stk4 v)
private def s4b (v : Inputs) : AxState Nat := frame v (cAxA16 v.a (d2 v) (h2 v)) (stk4 v)
private def s5 (v : Inputs) : AxState Nat := frame v (vmq v) (stk5 v)
private def s6a (v : Inputs) : AxState Nat := frame v (a3q v) (vmq v :: stk5 v)
private def s6b (v : Inputs) : AxState Nat := frame v (a34p v) (vmq v :: stk5 v)
private def s6c (v : Inputs) : AxState Nat := frame v (a34q v) (vmq v :: stk5 v)
private def s7 (v : Inputs) : AxState Nat := frame v (hb v) (a34q v :: vmq v :: stk5 v)
private def s8 (v : Inputs) : AxState Nat := frame v (subq v) (v.a :: hb v :: a34q v :: vmq v :: stk5 v)
private def s9 (v : Inputs) : AxState Nat := frame v (hb v) (subq v :: v.a :: hb v :: a34q v :: vmq v :: stk5 v)
private def s10 (v : Inputs) : AxState Nat := frame v (hs v) (hb v :: a34q v :: vmq v :: stk5 v)
private def s11 (v : Inputs) : AxState Nat :=
  {frame v (cAxG v.a (d2 v) (h2 v)) (stk5 v) with a := 0, s1 := v.a, s2 := v.a}

private theorem block1 (v : Inputs) : execute natAxOps axTk1 (s0 v) = some (.norm, s1 v) :=
  Blocks.run1 natAxOps cQ (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block2 (v : Inputs) : execute natAxOps axTk2 (s1 v) = some (.norm, s2 v) :=
  Blocks.run2 natAxOps cQ cM cE (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block3 (v : Inputs) : execute natAxOps axTk3 (s2 v) = some (.norm, s3 v) :=
  Blocks.run3 natAxOps cQ (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block4a (v : Inputs) : execute natAxOps axTk4a (s3 v) = some (.norm, s4a v) :=
  Blocks.run4a natAxOps cQ (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block4b (v : Inputs) : execute natAxOps axTk4b (s4a v) = some (.norm, s4b v) :=
  Blocks.run4b natAxOps cQ (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block5 (v : Inputs) : execute natAxOps axTk5 (s4b v) = some (.norm, s5 v) :=
  Blocks.run5 natAxOps cQ cM (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block6a (v : Inputs) : execute natAxOps axTk6a (s5 v) = some (.norm, s6a v) :=
  Blocks.run6a natAxOps cQ cM (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block6b (v : Inputs) : execute natAxOps axTk6b (s6a v) = some (.norm, s6b v) :=
  Blocks.run6b natAxOps cQ cM (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block6c (v : Inputs) : execute natAxOps axTk6c (s6b v) = some (.norm, s6c v) :=
  Blocks.run6c natAxOps cQ cM cE (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block7 (v : Inputs) : execute natAxOps axTk7 (s6c v) = some (.norm, s7 v) :=
  Blocks.run7 natAxOps cQ cM (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block8 (v : Inputs) : execute natAxOps axTk8 (s7 v) = some (.norm, s8 v) :=
  Blocks.run8 natAxOps cQ cM (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block9 (v : Inputs) : execute natAxOps axTk9 (s8 v) = some (.norm, s9 v) :=
  Blocks.run7 natAxOps cQ cM (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block10 (v : Inputs) : execute natAxOps axTk10 (s9 v) = some (.norm, s10 v) :=
  Blocks.run10 natAxOps cQ (fun _ _ => rfl) _ _ _ _ _ _ _ _ _ _

private theorem block11 (v : Inputs) : execute natAxOps axTk11 (s10 v) = some (.norm, s11 v) :=
  Blocks.run11 natAxOps cQ cM (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _ _ _ _ _ _

/-- Concatenation of all nongate instruction blocks. -/
private theorem body (v : Inputs) : execute natAxOps axTokensBody (s0 v) = some (.norm, s11 v) := by
  have h10_11 := execute_append_normal axTk10 axTk11 (by decide) (s9 v) (s10 v) (.norm,
    (s11 v)) (block10 v) (block11 v)
  have h9_11  := execute_append_normal axTk9 _ (by decide) (s8 v) (s9 v) _ (block9 v) h10_11
  have h8_11  := execute_append_normal axTk8 _ (by decide) (s7 v) (s8 v) _ (block8 v) h9_11
  have h7_11  := execute_append_normal axTk7 _ (by decide) (s6c v) (s7 v) _ (block7 v) h8_11
  have h6c_11 := execute_append_normal axTk6c _ (by decide) (s6b v) (s6c v) _ (block6c v) h7_11
  have h6b_11 := execute_append_normal axTk6b _ (by decide) (s6a v) (s6b v) _ (block6b v) h6c_11
  have h6a_11 := execute_append_normal axTk6a _ (by decide) (s5 v) (s6a v) _ (block6a v) h6b_11
  have h5_11  := execute_append_normal axTk5 _ (by decide) (s4b v) (s5 v) _ (block5 v) h6a_11
  have h4b_11 := execute_append_normal axTk4b _ (by decide) (s4a v) (s4b v) _ (block4b v) h5_11
  have h4a_11 := execute_append_normal axTk4a _ (by decide) (s3 v) (s4a v) _ (block4a v) h4b_11
  have h3_11  := execute_append_normal axTk3 _ (by decide) (s2 v) (s3 v) _ (block3 v) h4a_11
  have h2_11  := execute_append_normal axTk2 _ (by decide) (s1 v) (s2 v) _ (block2 v) h3_11
  have hbody  := execute_append_normal axTk1 _ (by decide) (s0 v) (s1 v) _ (block1 v) h2_11
  exact hbody

private theorem endToken (v : Inputs) : execute natAxOps axTokensGate (s0 v) =
  some (if v.a = d2 v then .norm else .brk 1,
    ⟨v.np, if v.a = h2 v then 0 else cAxG v.a (d2 v) (h2 v), stk5 v, v.w, 0, 0, 0, 0, 0, (p2 v).2⟩) := by
  have ran := body v
  rw [axTokensGate, execute_append natAxOps axTokensBody [.gate] (by decide), ran, Option.bind_some]
  simp only [execute, s11, frame, eq_self, and_self, ite_true]
  rfl

end AxiomRun

/-- Effect of the complete AX word, including the final gate test. -/
theorem execute_ax_word (np t w a d h pl : Nat) :
    let p1 := Cantor.unpair pl
    let p2 := Cantor.unpair p1.2
    let d2 := d + p2.1
    let h2 := h + p1.1
    let stk5 := [cAxA16 a d2 h2, cAxA5' a d2 h2, cAxA2 d2 h2, cAxA7 a d2 h2 d, cQ d h, t]
    let t' := if a = h2 then 0 else cAxG a d2 h2
    execute natAxOps axTokensGate ⟨np, t, [], w, a, d, h, 0, 0, pl⟩ =
      some (if a = d2 then .norm else .brk 1, ⟨np, t', stk5, w, 0, 0, 0, 0, 0, p2.2⟩) := by
  exact AxiomRun.endToken ⟨np, t, w, a, d, h, pl⟩

end OpenTuring.Calculus.CGB2.AxiomProgram
