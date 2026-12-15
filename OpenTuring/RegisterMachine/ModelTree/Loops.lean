/-
Copyright (c) 2026 Google LLC. All rights reserved.
Adapted under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.RegisterMachine.ModelTree

/-! Arithmetic countdowns inside a structured register program. Fix the occurrence
and exit before induction: the invariant only quantifies over arithmetic values. -/

@[expose] public section
namespace OpenTuring.RegisterMachine.ModelTree.Loops
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.RegisterMachine.ModelReachability

variable {R : Nat} {A : Type*} [L_arith.Structure A]
    {root : ProgramTree R} {fallback : Program (Fin R) (Fin root.size)}

/-- Reachability with fixed control labels and variable register files. -/
def Reach (root : ProgramTree R) (fallback : Program (Fin R) (Fin root.size))
    (k₀ tgt : Fin root.size) (r₀ r₁ : Fin R → A) : Prop :=
  ArithRMReachesExistsCode A (root.programWithFallback id fallback)
    (encodeRMStateA A ⟨k₀, r₀⟩) (encodeRMStateA A ⟨tgt, r₁⟩)

variable (hPA : A ⊨ PA)
include hPA

theorem reach_iff {k₀ tgt : Fin root.size} {r₀ r₁ : Fin R → A} :
    Reach root fallback k₀ tgt r₀ r₁ ↔
      ∃ len a b : A, ArithRMReaches A (root.programWithFallback id fallback)
        len a b ⟨k₀, r₀⟩ ⟨tgt, r₁⟩ := by
  constructor
  · rintro ⟨s₁, s₂, len, a, b, h1, h2, hreach⟩
    cases pa_encodeRMState_inj hPA h1
    cases pa_encodeRMState_inj hPA h2
    exact ⟨len, a, b, hreach⟩
  · rintro ⟨len, a, b, hreach⟩
    exact ⟨⟨k₀, r₀⟩, ⟨tgt, r₁⟩, len, a, b, rfl, rfl, hreach⟩

theorem join {k₀ k₁ k₂ : Fin root.size} {r₀ r₁ r₂ : Fin R → A}
    (h1 : Reach root fallback k₀ k₁ r₀ r₁) (h2 : Reach root fallback k₁ k₂ r₁ r₂) :
    Reach root fallback k₀ k₂ r₀ r₂ := by
  obtain ⟨n, a, b, first⟩ := (reach_iff hPA).mp h1
  obtain ⟨m, c, d, second⟩ := (reach_iff hPA).mp h2
  obtain ⟨u, v, both⟩ := arithRMReaches_trans hPA _ first second
  exact (reach_iff hPA).mpr ⟨addA A n m, u, v, both⟩

theorem at_exit {u : ProgramTree R} {ex : ProgramTree.Exit} {r₀ r₁ : Fin R → A}
    (ran : SubExecA root fallback A u r₀ ex r₁)
    {pref : List Bool} {k₀ tgt : Fin root.size}
    (hsub : root.subtree pref = some u) (hloc : root.locate pref 0 = some k₀.val)
    (htgt : root.exitTarget pref ex = some tgt) :
    Reach root fallback k₀ tgt r₀ r₁ := by
  apply (reach_iff hPA).mpr
  cases ex <;> first | exact ran pref k₀ hsub hloc tgt htgt | simp [ProgramTree.exitTarget] at htgt

theorem iteration (hw : root.wellFormed = true) {n : Nat} {l r : ProgramTree R}
    {r₀ r₁ r₂ : Fin R → A}
    (hl : SubExecA root fallback A l r₀ .norm r₁)
    (hr : SubExecA root fallback A r r₁ (.cont 1) r₂)
    {pref : List Bool} {k₀ : Fin root.size}
    (hsub : root.subtree pref = some (.node n l r))
    (hloc : root.locate pref 0 = some k₀.val) :
    Reach root fallback k₀ k₀ r₀ r₂ := by
  obtain ⟨rPC, hrLoc, _, hrTgt⟩ := ProgramTree.exitTarget_norm_append_false hw pref hsub k₀ hloc
  exact join hPA
    (at_exit hPA hl (ProgramTree.subtree_append_node root l r n pref hsub).1
      (ProgramTree.locate_subtree_node root l r n pref 0 k₀.val hsub hloc).1 hrTgt)
    (at_exit hPA hr (ProgramTree.subtree_append_node root l r n pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true root pref k₀ hloc))

theorem reach_defined {arity : Nat} (k₀ tgt : Fin root.size)
    {r₀ r₁ : (Fin arity → A) → Fin R → A}
    (h₀ : ∀ i, FiniteDefinableFunction L_arith A (fun x => r₀ x i))
    (h₁ : ∀ i, FiniteDefinableFunction L_arith A (fun x => r₁ x i)) :
    FiniteDefinable L_arith A (fun x => Reach root fallback k₀ tgt (r₀ x) (r₁ x)) :=
  (pa_definable2_arithRMReachesExists hPA (root.programWithFallback id fallback)).app₂
    ((pa_definableFun2_cPair hPA).app₂ (.const (ofNatA A k₀.val))
      (Arithmetic.RegisterDefinability.pack hPA h₀))
    ((pa_definableFun2_cPair hPA).app₂ (.const (ofNatA A tgt.val))
      (Arithmetic.RegisterDefinability.pack hPA h₁))

/-- In a definable two-coordinate family, every loop pass decreases the
first coordinate and increases the second. Neither need be standard. -/
theorem countdown (hw : root.wellFormed = true) {size : Nat} {l r : ProgramTree R}
    (state : A → A → Fin R → A)
    (defined : ∀ {f g : (Fin 2 → A) → A},
      FiniteDefinableFunction L_arith A f → FiniteDefinableFunction L_arith A g →
      ∀ i, FiniteDefinableFunction L_arith A (fun x => state (f x) (g x) i))
    (stop : ∀ a, SubExecA root fallback A (.node size l r)
      (state (zeroA A) a) .norm (state (zeroA A) a))
    (step : ∀ n a, ∃ mid,
      SubExecA root fallback A l (state (succA A n) a) .norm mid ∧
      SubExecA root fallback A r mid (.cont 1) (state n (succA A a)))
    (n a : A) : SubExecA root fallback A (.node size l r)
      (state n a) .norm (state (zeroA A) (addA A a n)) := by
  intro pref k₀ hsub hloc tgt htgt
  apply (reach_iff hPA).mp
  let P := fun n => ∀ a, Reach root fallback k₀ tgt
    (state n a) (state (zeroA A) (addA A a n))
  have inv : FiniteDefinable L_arith A (fun xs : Fin 1 → A => P (xs 0)) :=
    FiniteDefinable.all (reach_defined (root := root) (fallback := fallback) hPA k₀ tgt
      (defined (.proj 0) (.proj 1))
      (defined (.const _) (definable_add.app₂ (.proj 1) (.proj 0))))
  refine pa_induction hPA (P := P) inv ?_ ?_ n a
  · intro acc
    rw [(basicLaws_of_model hPA).add_zero]
    exact at_exit hPA (stop acc) hsub hloc htgt
  · intro m ih acc
    obtain ⟨mid, left, right⟩ := step m acc
    have next := ih (succA A acc)
    rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ] at next
    exact join hPA (iteration hPA hw left right hsub hloc) next

variable (hw : root.wellFormed = true) (hd : root.requiredDepths = (0, 0))
include hw hd

/-- Drain a source into a distinct accumulator; all other registers are framed. -/
theorem transfer (src dst : Fin R) (different : src ≠ dst) (regs : Fin R → A) :
    SubExecA root fallback A (.node 2 (.leaf (.dec src)) (.leaf (.incContinue dst 1))) regs .norm
      (Store.set (Store.set regs src (zeroA A)) dst (addA A (regs dst) (regs src))) := by
  let state := fun n a => Store.set (Store.set regs src n) dst a
  have start : state (regs src) (regs dst) = regs := by
    simp only [state, Store.set_same]
  suffices run : SubExecA root fallback A (.node 2 (.leaf (.dec src)) (.leaf (.incContinue dst 1)))
      (state (regs src) (regs dst)) .norm (state (zeroA A) (addA A (regs dst) (regs src))) by
    rw [start] at run
    exact run
  refine countdown hPA hw state ?_ ?_ ?_ _ _
  · intro f g hf hg
    exact Arithmetic.RegisterDefinability.update dst
      (Arithmetic.RegisterDefinability.update src (fun i => .const (regs i)) hf) hg
  · intro a
    exact subExecA_nodeLeftBrk1 (subExecA_decZero (wellFormed := hw) (depths := hd) hPA src
      (by simp [state, different]))
  · intro n a
    refine ⟨state n a, ?_, ?_⟩
    · have dec := subExecA_decSucc (fallback := fallback) (wellFormed := hw) (depths := hd)
        hPA (r := src) (regs := state (succA A n) a) (v := n) (by simp [state, different])
      simpa only [state, Store.set_comm _ different.symm, Store.set_set] using dec
    · simpa only [state, Store.get_set, Store.set_set] using
        subExecA_incContinue (fallback := fallback) (wellFormed := hw) hPA dst 1 (state n a)

/-- Drain a source into two distinct accumulators, advancing both by the
same offset. The two initial accumulator values need not agree. -/
theorem copyTwo (src dst₁ dst₂ : Fin R)
    (h₁ : src ≠ dst₁) (h₂ : src ≠ dst₂) (h₃ : dst₁ ≠ dst₂)
    (regs : Fin R → A) :
    SubExecA root fallback A (.node 3 (.leaf (.dec src))
      (.node 2 (.leaf (.inc dst₁)) (.leaf (.incContinue dst₂ 2)))) regs .norm
      (Store.set (Store.set (Store.set regs src (zeroA A))
        dst₁ (addA A (regs dst₁) (regs src))) dst₂ (addA A (regs dst₂) (regs src))) := by
  let state := fun n a b => Store.set (Store.set (Store.set regs src n) dst₁ a) dst₂ b
  let offset := fun n i => state n (addA A (regs dst₁) i) (addA A (regs dst₂) i)
  have start : offset (regs src) (zeroA A) = regs := by
    simp only [offset, state, (basicLaws_of_model hPA).add_zero, Store.set_same]
  suffices run : SubExecA root fallback A (.node 3 (.leaf (.dec src))
      (.node 2 (.leaf (.inc dst₁)) (.leaf (.incContinue dst₂ 2))))
      (offset (regs src) (zeroA A)) .norm (offset (zeroA A) (addA A (zeroA A) (regs src))) by
    rw [start, pa_zero_add hPA] at run
    exact run
  refine countdown hPA hw offset ?_ ?_ ?_ _ _
  · intro f g hf hg
    exact Arithmetic.RegisterDefinability.update dst₂
      (Arithmetic.RegisterDefinability.update dst₁
        (Arithmetic.RegisterDefinability.update src (fun i => .const (regs i)) hf)
        (definable_add.app₂ (.const _) hg))
      (definable_add.app₂ (.const _) hg)
  · intro i
    exact subExecA_nodeLeftBrk1 (subExecA_decZero (wellFormed := hw) (depths := hd) hPA src
      (by simp [offset, state, h₁, h₂]))
  · intro n i
    let a := addA A (regs dst₁) i
    let b := addA A (regs dst₂) i
    refine ⟨state n a b, ?_, ?_⟩
    · have dec := subExecA_decSucc (fallback := fallback) (wellFormed := hw) (depths := hd)
        hPA (r := src) (regs := state (succA A n) a b) (v := n) (by simp [state, h₁, h₂])
      simpa only [state, Store.set_comm _ h₂.symm, Store.set_comm _ h₁.symm, Store.set_set] using dec
    · have inc := subExecA_inc (fallback := fallback) (wellFormed := hw) hPA dst₁ (state n a b)
      have left : SubExecA root fallback A (.leaf (.inc dst₁)) (state n a b) .norm
          (state n (succA A a) b) := by
        simpa only [state, Store.get_set_other _ _ _ _ h₃, Store.get_set,
          Store.set_comm _ h₃.symm, Store.set_set] using inc
      refine subExecA_nodeSeqContEsc (wellFormed := hw) hPA left ?_
      simpa only [offset, state, a, b, (basicLaws_of_model hPA).add_succ,
        Store.get_set, Store.set_set] using
        subExecA_incContinue (fallback := fallback) (wellFormed := hw) hPA dst₂ 2
          (state n (succA A a) b)

end OpenTuring.RegisterMachine.ModelTree.Loops
