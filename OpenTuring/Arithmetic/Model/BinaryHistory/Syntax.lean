/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OpenTuring.Arithmetic.Model.FormulaBuilders
public import OpenTuring.Machine.Binary.Terminal.Transition

/-! Construct arithmetic history sentences without importing PA or its coding proofs. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Model.BinaryHistory
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.Machine.Binary.Terminal

/-- Encode an optional TM state as a natural number (`none ↦ 0`, `some q ↦ q + 1`). -/
def stateToNat {N : ℕ} : Option (Fin N) → ℕ
  | none => 0
  | some q => q.val + 1

/-- Syntactic configuration unpacking `z = cPair q (cPair L (cPair c R))`. -/
def fUnpack {n : ℕ} (z q L c R : L_arith.Term (Empty ⊕ Fin n)) :
    L_arith.BoundedFormula Empty n :=
  let z' := liftT (Nat.le_add_right n 2) z
  let q' := liftT (Nat.le_add_right n 2) q
  let L' := liftT (Nat.le_add_right n 2) L
  let c' := liftT (Nat.le_add_right n 2) c
  let R' := liftT (Nat.le_add_right n 2) R
  let rest : L_arith.Term (Empty ⊕ Fin (n + 2)) := bvarA ⟨n, by omega⟩
  let cr : L_arith.Term (Empty ⊕ Fin (n + 2)) := bvarA ⟨n + 1, by omega⟩
  BoundedFormula.ex (BoundedFormula.ex (
    fCPair q' rest z' ⊓ fCPair L' cr rest ⊓ fCPair c' R' cr))

/-- Syntactic single-step TM transition formula `ArithStepA A M z z'`. -/
def fStep {N : ℕ} (M : TM N) {n : ℕ} (z z' : L_arith.Term (Empty ⊕ Fin n)) :
    L_arith.BoundedFormula Empty n :=
  -- Quantify `q, L, c, R, q', L', c', R'` (8 variables: n .. n+7)
  let z8 := liftT (Nat.le_add_right n 8) z
  let z'8 := liftT (Nat.le_add_right n 8) z'
  let q : L_arith.Term (Empty ⊕ Fin (n + 8)) := bvarA ⟨n, by omega⟩
  let L : L_arith.Term (Empty ⊕ Fin (n + 8)) := bvarA ⟨n + 1, by omega⟩
  let c : L_arith.Term (Empty ⊕ Fin (n + 8)) := bvarA ⟨n + 2, by omega⟩
  let R : L_arith.Term (Empty ⊕ Fin (n + 8)) := bvarA ⟨n + 3, by omega⟩
  let q' : L_arith.Term (Empty ⊕ Fin (n + 8)) := bvarA ⟨n + 4, by omega⟩
  let L' : L_arith.Term (Empty ⊕ Fin (n + 8)) := bvarA ⟨n + 5, by omega⟩
  let c' : L_arith.Term (Empty ⊕ Fin (n + 8)) := bvarA ⟨n + 6, by omega⟩
  let R' : L_arith.Term (Empty ⊕ Fin (n + 8)) := bvarA ⟨n + 7, by omega⟩
  let branches : List (L_arith.BoundedFormula Empty (n + 8)) :=
    (List.finRange N).flatMap fun qi =>
      [false, true].map fun b =>
        let tr := M.trans qi b
        let bNum : L_arith.Term (Empty ⊕ Fin (n + 8)) := numTerm (if b then 1 else 0)
        let q'Num : L_arith.Term (Empty ⊕ Fin (n + 8)) := numTerm (stateToNat tr.next)
        let wNum : L_arith.Term (Empty ⊕ Fin (n + 8)) := numTerm (if tr.write then 1 else 0)
        let dirF : L_arith.BoundedFormula Empty (n + 8) :=
          match tr.dir with
          | .left =>
            eqFA L (tAdd (tMul (numTerm 2) L') c') ⊓
            (eqFA c' tZero ⊔ eqFA c' (numTerm 1)) ⊓
            eqFA R' (tAdd wNum (tMul (numTerm 2) R))
          | .right =>
            eqFA L' (tAdd wNum (tMul (numTerm 2) L)) ⊓
            eqFA R (tAdd (tMul (numTerm 2) R') c') ⊓
            (eqFA c' tZero ⊔ eqFA c' (numTerm 1))
        eqFA q (numTerm (qi.val + 1)) ⊓ eqFA c bNum ⊓ eqFA q' q'Num ⊓ dirF
  let body : L_arith.BoundedFormula Empty (n + 8) :=
    fUnpack z8 q L c R ⊓ fUnpack z'8 q' L' c' R' ⊓
    ((eqFA q tZero ⊓ eqFA z'8 z8) ⊔ fDisj branches)
  BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex
    (BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex body)))))))

/-- A halting history with its length supplied as bound variable zero. -/
def haltingHistoryAt {N : ℕ} [NeZero N] (M : TM N) : L_arith.BoundedFormula Empty 1 :=
  -- Bound vars: k (0), a (1), b (2)
  let k : L_arith.Term (Empty ⊕ Fin 3) := bvarA 0
  let a : L_arith.Term (Empty ⊕ Fin 3) := bvarA 1
  let b : L_arith.Term (Empty ⊕ Fin 3) := bvarA 2
  -- Init: `∃ z₀ q L c R, fBeta a b 0 z₀ ∧ fUnpack z₀ q L c R ∧ q = 1 ∧ L = 0 ∧ c = 0 ∧ R = 0`
  let fInit : L_arith.BoundedFormula Empty 3 :=
    BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex
      (let z0 := bvarA 3; let q := bvarA 4; let L := bvarA 5; let c := bvarA 6; let R := bvarA 7
       fBeta (liftT (by omega) a) (liftT (by omega) b) tZero z0 ⊓
       fUnpack z0 q L c R ⊓
       eqFA q (numTerm 1) ⊓ eqFA L tZero ⊓ eqFA c tZero ⊓ eqFA R tZero)))))
  -- Step: `∀ i, i < k → ∃ z₁ z₂, fBeta a b i z₁ ∧ fBeta a b (S i) z₂ ∧ fStep M z₁ z₂`
  let fAllSteps : L_arith.BoundedFormula Empty 3 :=
    BoundedFormula.all
      (let i : L_arith.Term (Empty ⊕ Fin 4) := bvarA 3
       let k' := liftT (Nat.le_succ 3) k
       let a' := liftT (Nat.le_succ 3) a
       let b' := liftT (Nat.le_succ 3) b
       fLt i k' ⟹
         BoundedFormula.ex (BoundedFormula.ex
           (let z1 : L_arith.Term (Empty ⊕ Fin 6) := bvarA 4
            let z2 : L_arith.Term (Empty ⊕ Fin 6) := bvarA 5
            fBeta (liftT (by omega) a') (liftT (by omega) b') (liftT (by omega) i) z1 ⊓
            fBeta (liftT (by omega) a') (liftT (by omega) b') (tSucc (liftT (by omega) i)) z2 ⊓
            fStep M z1 z2)))
  -- Halt: `∃ zₖ q L c R, fBeta a b k zₖ ∧ fUnpack zₖ q L c R ∧ q = 0`
  let fHalt : L_arith.BoundedFormula Empty 3 :=
    BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.ex
      (let zk := bvarA 3; let q := bvarA 4; let L := bvarA 5; let c := bvarA 6; let R := bvarA 7
       fBeta (liftT (by omega) a) (liftT (by omega) b) (liftT (by omega) k) zk ⊓
       fUnpack zk q L c R ⊓
       eqFA q tZero)))))
  BoundedFormula.ex (BoundedFormula.ex (fInit ⊓ fAllSteps ⊓ fHalt))

/-- Closed `Σ₁` sentence asserting the existence of a `β`-coded halting history. -/
def sigma1Halts {N : ℕ} [NeZero N] (M : TM N) : L_arith.Sentence :=
  (haltingHistoryAt M).ex

/-- The time includes the transition into the terminal state. -/
def haltsWithin {N : Nat} [NeZero N] (M : TM N) (b : Nat) : L_arith.Sentence :=
  (fLt (bvarA 0) (numTerm (b+1)) ⊓ haltingHistoryAt M).ex

end OpenTuring.Arithmetic.Model.BinaryHistory
