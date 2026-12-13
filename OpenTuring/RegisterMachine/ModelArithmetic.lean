/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module

public import OpenTuring.Arithmetic.BetaTraces
public import OpenTuring.Arithmetic.Model.PA.Tuples
public import OpenTuring.RegisterMachine.Basic

/-! Internal register states, steps, and traces in a first-order PA model. -/

@[expose] public section

namespace OpenTuring.Arithmetic.Model

open _root_.FirstOrder _root_.FirstOrder.Language


section RMArith

/-- Register-machine state whose register contents live in an arbitrary `L_arith`-structure `A`. -/
structure ArithRMState (A : Type*) (R P : ℕ) where
  pc : Fin P
  regs : Fin R → A

/-- Interpret a standard register file in the arithmetic structure. -/
def ArithRMState.ofNat (A : Type*) [L_arith.Structure A] {R P : Nat}
    (s : OpenTuring.RegisterMachine.State (Fin R) (Fin P)) : ArithRMState A R P :=
  ⟨s.pc, fun r => ofNatA A (s.regs r)⟩

/-- Encode an `ArithRMState A R P` into a single element of `A` via `cPairA pc (packFinA regs)`. -/
noncomputable def encodeRMStateA (A : Type*) [L_arith.Structure A] {R P : ℕ}
    (s : ArithRMState A R P) : A :=
  cPairA A (ofNatA A s.pc.val) (packFinA A s.regs)

theorem pa_encodeRMState_inj {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA) {R P : ℕ}
    {s₁ s₂ : ArithRMState A R P} (h : encodeRMStateA A s₁ = encodeRMStateA A s₂) : s₁ = s₂ := by
  have h1 := pa_cPair_inj hPA h
  have hpc : s₁.pc = s₂.pc := Fin.ext (pa_ofNat_inj hPA h1.1)
  have hregs : s₁.regs = s₂.regs := by
    have hu := congrArg (unpackFinA A R) h1.2
    simpa only [pa_unpackFin_packFin hPA] using hu
  cases s₁; cases s₂; cases hpc; subst hregs; rfl

/-- Single register-machine step relation in `A` (stuttering on `.halt`). -/
def ArithRMStep (A : Type*) [L_arith.Structure A] {R P : ℕ}
    (prog : OpenTuring.RegisterMachine.Program (Fin R) (Fin P)) (s s' : ArithRMState A R P) : Prop :=
  match prog s.pc with
  | .halt => s' = s
  | .jmp tgt => s' = { pc := tgt, regs := s.regs }
  | .inc k nxt =>
    s' = { pc := nxt, regs := OpenTuring.Store.set s.regs k (succA A (s.regs k)) }
  | .decNZ k zNxt nzNxt =>
    (s.regs k = zeroA A ∧ s' = { pc := zNxt, regs := s.regs }) ∨
    (∃ r' : A, s.regs k = succA A r' ∧
      s' = { pc := nzNxt, regs := OpenTuring.Store.set s.regs k r' })

/-- Single register-machine step on `encodeRMStateA` codes inside `A`. -/
def ArithRMStepCode (A : Type*) [L_arith.Structure A] {R P : ℕ}
    (prog : OpenTuring.RegisterMachine.Program (Fin R) (Fin P)) (z z' : A) : Prop :=
  ∃ s s' : ArithRMState A R P,
    z = encodeRMStateA A s ∧ z' = encodeRMStateA A s' ∧ ArithRMStep A prog s s'

/-- `k`-step `β`-sequence reachability for `prog` from `s₀` to `sₖ` inside `A`. -/
def ArithRMReaches (A : Type*) [L_arith.Structure A] {R P : ℕ}
    (prog : OpenTuring.RegisterMachine.Program (Fin R) (Fin P)) (k a b : A) (s₀ sₖ : ArithRMState A R P) : Prop :=
  OpenTuring.Arithmetic.BetaTraces.Trace (ArithRMStepCode A prog) k a b
    (encodeRMStateA A s₀) (encodeRMStateA A sₖ)

/-- `prog` reaches a `.halt` instruction from `s₀` along a `β`-coded trajectory of length `k` in
`A`. -/
def ArithRMHalts (A : Type*) [L_arith.Structure A] {R P : ℕ}
    (prog : OpenTuring.RegisterMachine.Program (Fin R) (Fin P)) (s₀ : ArithRMState A R P) : Prop :=
  ∃ (k a b : A) (sₖ : ArithRMState A R P),
    ArithRMReaches A prog k a b s₀ sₖ ∧ prog sₖ.pc = .halt

theorem arithRMStep_single_step {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA) {R P : ℕ}
    (prog : OpenTuring.RegisterMachine.Program (Fin R) (Fin P)) {s₀ s₁ : ArithRMState A R P} (h : ArithRMStep A prog s₀ s₁) :
    ∃ a b : A, ArithRMReaches A prog (ofNatA A 1) a b s₀ s₁ := by
  exact OpenTuring.Arithmetic.BetaTraces.single hPA ⟨s₀, s₁, rfl, rfl, h⟩

theorem arithRMReaches_trans {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA) {R P : Nat}
    (p : OpenTuring.RegisterMachine.Program (Fin R) (Fin P))
    {n a b m c d : A} {start middle finish : ArithRMState A R P}
    (first : ArithRMReaches A p n a b start middle)
    (last : ArithRMReaches A p m c d middle finish) :
    ∃ e f, ArithRMReaches A p (addA A n m) e f start finish :=
  OpenTuring.Arithmetic.BetaTraces.trans hPA first last

end RMArith

end OpenTuring.Arithmetic.Model
