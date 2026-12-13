/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Berkeley_279.Search.Arithmetic
public import Berkeley_279.Search.AxiomTokens
public import OpenTuring.Calculus.CGB2.AxiomProgram.Nat
public import OpenTuring.Calculus.CGB2.BeforeAX.Execution

/-! Constructive AX and command simulation. Primitive tree execution and
arithmetic macros are imported through separate proof interfaces. -/

open OpenTuring.Encoding.Pairing

@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Berkeley_279.Search
open TreeData OpenTuring
open OpenTuring.RegisterMachine (ProgramTree DAGPrim)
open OpenTuring.Calculus.CGB2

/-! ## Physical realization of the symbolic AX interpreter -/

open Berkeley_279.Search Berkeley_279.Search.AxiomTokens OpenTuring.Calculus.CGB2.AxiomProgram

def axiomRegisters (s : (AxState Nat)) : Fin registerCount → ℕ :=
  Berkeley_279.Search.registers s.np s.t ((List.foldr Cantor.pair) s.w0 s.stk) s.a s.d s.h s.s1 s.s2 s.pl

theorem axiomStep_runs (a : AxAtom) (s s' : (AxState Nat))
    (h : (stepNormal natAxOps) s a = some s') :
    match a with
    | .inc1 => SubExecNat registerNode_52 (axiomRegisters s) .norm (axiomRegisters s')
    | .p0 => SubExecNat registerNode_59 (axiomRegisters s) .norm (axiomRegisters s')
    | .ph => SubExecNat registerNode_63 (axiomRegisters s) .norm (axiomRegisters s')
    | .pd => SubExecNat registerNode_69 (axiomRegisters s) .norm (axiomRegisters s')
    | .pa => SubExecNat registerNode_83 (axiomRegisters s) .norm (axiomRegisters s')
    | .opI => SubExecNat registerNode_75 (axiomRegisters s) .norm (axiomRegisters s')
    | .unpH => SubExecNat registerNode_79 (axiomRegisters s) .norm (axiomRegisters s')
    | .a7Head => SubExecNat registerNode_86 (axiomRegisters s) .norm (axiomRegisters s')
    | .aToT => SubExecNat registerNode_141 (axiomRegisters s) .norm (axiomRegisters s')
    | .gate => True := by
  cases a
  case inc1 =>
    simp only [stepNormal, Option.some.injEq] at h
    subst s'
    dsimp only [axiomRegisters]
    exact subExecNat_inc_eq ((OpenTuring.Calculus.CGB2.Registers.assembleTotal_set Berkeley_279.Search.registerPlacement Berkeley_279.Search.registerPlacement_covers .top ⟨_, _, _, _, _, _, _, _, _⟩ _))
  case gate => cases h
  case aToT =>
    rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    by_cases scratch : s1 = 0 ∧ s2 = 0
    · rcases scratch with ⟨rfl, rfl⟩
      have step : some (⟨np, t, stk, w0, 0, d, h0, a0, a0, pl⟩ : (AxState Nat)) = some s' := h
      injection step with eq
      subst s'
      simpa only [axiomRegisters, Nat.zero_add] using
        registerNode_141_runs np t ((List.foldr Cantor.pair) w0 stk) d h0 pl a0 0 0
    · have step : (if s1 = 0 ∧ s2 = 0 then
          some (⟨np, t, stk, w0, 0, d, h0, a0, a0, pl⟩ : (AxState Nat)) else none) = some s' := h
      rw [ite_eq_right scratch] at step
      cases step
  all_goals
    rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h
    split_ifs at h with scratch
    rcases scratch with ⟨rfl, rfl⟩
    first
    | (simp only [Option.some.injEq] at h; subst s'
       first
       | exact registerNode_59_runs np t ((List.foldr Cantor.pair) w0 stk) a0 d h0 pl
       | exact registerNode_63_runs np t ((List.foldr Cantor.pair) w0 stk) a0 d h0 pl
       | exact registerNode_69_runs np t ((List.foldr Cantor.pair) w0 stk) a0 d h0 pl
       | exact registerNode_83_runs np t ((List.foldr Cantor.pair) w0 stk) a0 d h0 pl
       | exact registerNode_79_runs np t ((List.foldr Cantor.pair) w0 stk) a0 d h0 pl
       | exact registerNode_86_runs np t ((List.foldr Cantor.pair) w0 stk) a0 d h0 pl)
    | (cases stk with
       | nil => cases h
       | cons top rest =>
         simp only [Option.some.injEq] at h
         subst s'
         simpa only [axiomRegisters, List.foldr_cons, List.foldr_nil, Cantor.unpairLeft_pair, Cantor.unpairRight_pair] using
           registerNode_75_runs np t (Cantor.pair top ((List.foldr Cantor.pair) w0 rest)) a0 d h0 pl)

theorem parseAxAtoms_soundNat (t : ProgramTree registerCount) :
    ∀ (xs : List AxAtom) (s s' : (AxState Nat)) (ex : ProgramTree.Exit),
      parseAxAtoms t = some xs → (execute natAxOps) xs s = some (ex, s') →
      SubExecNat t (axiomRegisters s) ex (axiomRegisters s') := by
  intro xs s s' ex parsed ran
  exact parse_sound natAxOps atomTree (fun t x e y => SubExecNat t (axiomRegisters x) e (axiomRegisters y))
    (fun {atom x y} live step => by
      cases atom <;> first | contradiction | exact axiomStep_runs _ x y step)
    (fun {initial next exit} gate => by
      rcases initial with ⟨np, t0, stk, w0, sa, d, h0, s1, s2, pl⟩
      simp only [execute] at gate
      by_cases hok : sa = 0 ∧ s1 = s2
      · rw [ite_eq_left hok] at gate
        rcases hok with ⟨rfl, hs⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at gate
        rcases gate with ⟨rfl, rfl⟩
        subst hs
        exact registerNode_148_runs np t0 ((List.foldr Cantor.pair) w0 stk) d h0 s1 pl
      · rw [ite_eq_right hok] at gate; cases gate)
    subExecNat_nodeSeqNorm (subExecNat_nodeSeqBrk (by decide : 0 < 1)) parsed ran

theorem registerNode_164_runs (np t w a d h pl : ℕ) :
    let p1 := Cantor.unpair pl
    let p2 := Cantor.unpair p1.2
    let d2 := d + p2.1
    let h2 := h + p1.1
    let mem' := ((stepCommand nativeOperations ⟨[]⟩) (.ax a p2.1 p1.1) ⟨t, w, d, h⟩).getD ⟨0, 0, 0, 0⟩
    SubExecNat registerNode_164 (Berkeley_279.Search.registers np t w a d h 0 0 pl)
      (if a = d2 then .norm else .brk 1)
      (Berkeley_279.Search.registers np (if a = h2 then 0 else cAxG a d2 h2) mem'.w 0 0 0 0 0 p2.2) := by
  have hd := parseAxAtoms_soundNat registerNode_164 axTokensGate _ _ _
    parseAxAtoms_registerNode_164 (execute_ax_word np t w a d h pl)
  exact hd

theorem registerNode_168_runs (np t w d h pl : ℕ) :
    let p := Cantor.unpair pl
    let mem' := ((stepCommand nativeOperations ⟨[]⟩) (.mp p.1) ⟨t, w, d, h⟩).getD ⟨0, 0, 0, 0⟩
    SubExecNat registerNode_168 (Berkeley_279.Search.registers np t w 0 d h 0 0 pl) .norm
      (Berkeley_279.Search.registers np mem'.t mem'.w 0 mem'.d mem'.h 0 0 p.2) := by
  intro p mem'
  have h93 := registerNode_86_runs np t w 0 d h pl
  have h53 := registerNode_54_runs np w 0 (d + Cantor.unpairLeft pl) h 0 (Cantor.unpairRight pl) (cI t (d + Cantor.unpairLeft pl)) 0
  rw [Nat.zero_add] at h53
  have h11 := registerNode_11_runs np 0 w 0 (d + Cantor.unpairLeft pl) h (cI t (d + Cantor.unpairLeft pl)) 0 (Cantor.unpairRight pl)
  by_cases heq : h = cI t (d + Cantor.unpairLeft pl)
  · have h178 : SubExecNat registerNode_168 (Berkeley_279.Search.registers np t w 0 d h 0 0 pl) .norm
        (Berkeley_279.Search.registers np (d + Cantor.unpairLeft pl) (Cantor.pair 0 w) 0 (d + Cantor.unpairLeft pl) 0 0 0 (Cantor.unpairRight pl)) :=
      subExecNat_nodeSeqNorm h93 (subExecNat_nodeSeqNorm h53
        (subExecNat_nodeSeqNorm (h11.1 heq) (registerNode_69_runs np 0 w 0 (d + Cantor.unpairLeft pl) 0 (Cantor.unpairRight pl))))
    have hm : mem' = ⟨d + Cantor.unpairLeft pl, Cantor.pair 0 w, d + Cantor.unpairLeft pl, 0⟩ :=
      congrArg (fun o : Option (Memory Nat) => o.getD ⟨0, 0, 0, 0⟩)
        (step_mp_of_match (m := ⟨t, w, d, h⟩) heq)
    rw [hm]; exact h178
  · have h178 : SubExecNat registerNode_168 (Berkeley_279.Search.registers np t w 0 d h 0 0 pl) .norm
        (Berkeley_279.Search.registers np 0 w 0 (d + Cantor.unpairLeft pl) 0 0 0 (Cantor.unpairRight pl)) :=
      subExecNat_nodeSeqNorm h93 (subExecNat_nodeSeqNorm h53
        (subExecNat_nodeLeftBrk1 (h11.2 heq)))
    have hm : mem' = ⟨0, w, d + Cantor.unpairLeft pl, 0⟩ :=
      congrArg (fun o : Option (Memory Nat) => o.getD ⟨0, 0, 0, 0⟩)
        (step_mp_of_mismatch (m := ⟨t, w, d, h⟩) heq)
    rw [hm]; exact h178

theorem registerNode_173_runs (np t w d h pl : ℕ) :
    SubExecNat registerNode_173 (Berkeley_279.Search.registers np t w 0 d h 0 0 pl) .norm
      (Berkeley_279.Search.registers np h w 0 d (t + h) 0 0 pl) := by
  have h53 := registerNode_54_runs np w 0 d h 0 pl t 0
  have h69 := registerNode_62_runs np 0 w 0 d h t pl
  rw [Nat.zero_add] at h53 h69
  exact subExecNat_nodeSeqNorm h53 h69


end Berkeley_279.Search
