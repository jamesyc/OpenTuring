/-
Copyright (c) 2026 Google LLC. All rights reserved.
Adapted under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Models

@[expose] public section
namespace OpenTuring.ClassicalProof

/-- Inequality $s \neq t := \neg (s = t)$. -/
abbrev paNe (s t : PATerm) : PAFormula := .not (.eq s t)

/-- Finite disjunction of a list of `PAFormula`s. -/
def paDisjList : List PAFormula → PAFormula
  | [] => .bot
  | [φ] => φ
  | φ :: rest => .or φ (paDisjList rest)

/-- Gödel's $\beta$-function graph $\beta(c, d, i) = r$, defined by
$\exists q,\; c = q \cdot (1 + (i + 1) d) + r \land r < 1 + (i + 1) d$. -/
def paBetaEq (c d i r : PATerm) : PAFormula :=
  let m := PATerm.succ (.mul (.succ i) d)
  let q := max (max c.freshVar m.freshVar) r.freshVar
  .ex q (.and (.eq c (.add (.mul (.var q) m) r)) (paLt r m))

/-- Symbolic Cantor-pairing expression over variable indices and small natural constants,
used to arithmetize nested Cantor codes without expanding large numerals. -/
inductive PairingTerm : Type where
  | var (x : ℕ) : PairingTerm
  | const (n : ℕ) : PairingTerm
  | pair (a b : PairingTerm) : PairingTerm
  deriving DecidableEq, Repr

/-- Number of fresh existential variables allocated when translating a `PairingTerm`. -/
def PairingTerm.numVars : PairingTerm → ℕ
  | .var _ | .const _ => 0
  | .pair a b => 2 + a.numVars + b.numVars

/-- Translate `out = e` into a `PAFormula`, allocating fresh intermediate variables starting at
`base`. -/
def PairingTerm.eqFormula : PairingTerm → PATerm → ℕ → PAFormula
  | .var x, out, _ => .eq out (.var x)
  | .const n, out, _ => .eq out (.ofNat n)
  | .pair a b, out, base =>
    .ex base (.ex (base + 1)
      (.and (paCantorPairEq (.var base) (.var (base + 1)) out)
        (.and (a.eqFormula (.var base) (base + 2))
          (b.eqFormula (.var (base + 1)) (base + 2 + a.numVars)))))

/-- Smallest variable index strictly greater than every variable in a `PairingTerm`. -/
def PairingTerm.freshVar : PairingTerm → ℕ
  | .var x => x + 1
  | .const _ => 0
  | .pair a b => max a.freshVar b.freshVar

namespace Arithmetic.PAM
variable {M : Type*} [PAStructure M] [PAModel M]

omit [PAModel M] in
theorem evalIn_update_of_freshVar_le (v : ℕ → PAM M) {t : PATerm} {x : ℕ} (a : PAM M)
    (h : t.freshVar ≤ x) : PATerm.evalIn (Function.update v x a) t = PATerm.evalIn v t :=
  evalIn_update_of_hasVar_false v a (hasVar_false_of_freshVar_le h)

omit [PAModel M] in
theorem paDisjList_holdsIn_iff (v : ℕ → PAM M) (L : List PAFormula) :
    PAFormula.HoldsIn v (paDisjList L) ↔ ∃ φ ∈ L, PAFormula.HoldsIn v φ := by
  match L with
  | [] => simp [paDisjList, PAFormula.HoldsIn]
  | [φ] => simp [paDisjList]
  | φ :: ψ :: rest =>
    simp only [paDisjList, PAFormula.HoldsIn, paDisjList_holdsIn_iff v (ψ :: rest),
      List.mem_cons, exists_eq_or_imp]

/-- Evaluate a symbolic `PairingTerm` in `PAM M`. -/
noncomputable def evalPairingTerm (v : ℕ → PAM M) : PairingTerm → PAM M
  | .var x => v x
  | .const n => (n : PAM M)
  | .pair a b => mPair (evalPairingTerm v a) (evalPairingTerm v b)

theorem evalPairingTerm_congr {v₁ v₂ : ℕ → PAM M} {e : PairingTerm}
    (h : ∀ x < e.freshVar, v₁ x = v₂ x) :
    evalPairingTerm v₁ e = evalPairingTerm v₂ e := by
  induction e with
  | var x => exact h x (Nat.lt_succ_self x)
  | const _ => rfl
  | pair a b iha ihb =>
    refine congrArg₂ mPair (iha fun x hx ↦ h x ?_) (ihb fun x hx ↦ h x ?_)
    · exact lt_of_lt_of_le hx (Nat.le_max_left _ _)
    · exact lt_of_lt_of_le hx (Nat.le_max_right _ _)

theorem evalPairingTerm_update_fresh (v : ℕ → PAM M) {e : PairingTerm} {x : ℕ} (a : PAM M)
    (h : e.freshVar ≤ x) : evalPairingTerm (Function.update v x a) e = evalPairingTerm v e :=
  evalPairingTerm_congr fun (y : ℕ) _ ↦ Function.update_of_ne (by omega : y ≠ x) a v

theorem eqFormula_holdsIn_iff (e : PairingTerm) (out : PATerm) (base : ℕ) (v : ℕ → PAM M)
    (he : e.freshVar ≤ base) (hout : out.freshVar ≤ base) :
    PAFormula.HoldsIn v (e.eqFormula out base) ↔ PATerm.evalIn v out = evalPairingTerm v e := by
  induction e generalizing out base v with
  | var x =>
    simp [PairingTerm.eqFormula, PAFormula.HoldsIn, evalPairingTerm]
  | const n =>
    simp [PairingTerm.eqFormula, PAFormula.HoldsIn, evalPairingTerm]
  | pair a b iha ihb =>
    simp only [PairingTerm.freshVar, Nat.max_le] at he
    rcases he with ⟨ha, hb⟩
    simp only [PairingTerm.eqFormula, PAFormula.HoldsIn]
    constructor
    · rintro ⟨va, vb, hpair, haeq, hbeq⟩
      set v' := Function.update (Function.update v base va) (base + 1) vb
      have hv_base : v' base = va := by simp [v']
      have hv_base1 : v' (base + 1) = vb := by simp [v']
      have hout_eq : PATerm.evalIn v' out = PATerm.evalIn v out := by
        dsimp only [v']
        rw [evalIn_update_of_freshVar_le _ _ (by omega),
          evalIn_update_of_freshVar_le _ _ hout]
      have hpair' : PATerm.evalIn v out = mPair va vb := by
        have hp := (paCantorPairEq_holdsIn_iff v' (.var base) (.var (base + 1)) out).mp hpair
        simpa [hv_base, hv_base1, hout_eq] using hp
      have ha' : va = evalPairingTerm v a := by
        have h1 := (iha (.var base) (base + 2) v' (by omega)
          (by simp [PATerm.freshVar])).mp haeq
        dsimp only [v'] at h1
        rw [evalIn_var, evalPairingTerm_update_fresh _ _ (by omega),
          evalPairingTerm_update_fresh _ _ ha] at h1
        simpa [Function.update_of_ne (by omega : base ≠ base + 1)] using h1
      have hb' : vb = evalPairingTerm v b := by
        have h2 := (ihb (.var (base + 1)) (base + 2 + a.numVars) v' (by omega)
          (by simp [PATerm.freshVar])).mp hbeq
        dsimp only [v'] at h2
        rw [evalIn_var, evalPairingTerm_update_fresh _ _ (by omega),
          evalPairingTerm_update_fresh _ _ hb] at h2
        simpa using h2
      rw [hpair', ha', hb', evalPairingTerm]
    · intro heq
      refine ⟨evalPairingTerm v a, evalPairingTerm v b, ?_⟩
      set v' := Function.update (Function.update v base (evalPairingTerm v a))
        (base + 1) (evalPairingTerm v b)
      have hv_base : v' base = evalPairingTerm v a := by simp [v']
      have hv_base1 : v' (base + 1) = evalPairingTerm v b := by simp [v']
      have hout_eq : PATerm.evalIn v' out = PATerm.evalIn v out := by
        dsimp only [v']
        rw [evalIn_update_of_freshVar_le _ _ (by omega),
          evalIn_update_of_freshVar_le _ _ hout]
      refine ⟨?_, ?_, ?_⟩
      · rw [paCantorPairEq_holdsIn_iff]
        simp only [evalIn_var, hv_base, hv_base1, hout_eq]
        exact heq
      · rw [iha (.var base) (base + 2) v' (by omega) (by simp [PATerm.freshVar]),
          evalIn_var, hv_base]
        dsimp only [v']
        rw [evalPairingTerm_update_fresh _ _ (by omega), evalPairingTerm_update_fresh _ _ ha]
      · rw [ihb (.var (base + 1)) (base + 2 + a.numVars) v' (by omega)
          (by simp [PATerm.freshVar]), evalIn_var, hv_base1]
        dsimp only [v']
        rw [evalPairingTerm_update_fresh _ _ (by omega), evalPairingTerm_update_fresh _ _ hb]
theorem paBetaEq_holdsIn_iff (v : ℕ → PAM M) (c d i r : PATerm) :
    PAFormula.HoldsIn v (paBetaEq c d i r) ↔
      mBeta (PATerm.evalIn v c) (PATerm.evalIn v d) (PATerm.evalIn v i) =
        PATerm.evalIn v r := by
  let m := PATerm.succ (.mul (.succ i) d)
  let q := max (max c.freshVar m.freshVar) r.freshVar
  have hc : c.freshVar ≤ q := le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hm : m.freshVar ≤ q := le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hr : r.freshVar ≤ q := Nat.le_max_right _ _
  have hmev : PATerm.evalIn v m = 1 + (PATerm.evalIn v i + 1) * PATerm.evalIn v d := by
    simp only [m, evalIn_succ, evalIn_mul]
    ring
  change PAFormula.HoldsIn v (.ex q (.and (.eq c (.add (.mul (.var q) m) r)) (paLt r m))) ↔ _
  simp only [PAFormula.HoldsIn, paLt_holdsIn_iff, evalIn_add, evalIn_mul, evalIn_var, mBeta]
  set mod := 1 + (PATerm.evalIn v i + 1) * PATerm.evalIn v d
  have hpos : 0 < mod := ⟨(PATerm.evalIn v i + 1) * PATerm.evalIn v d, by ring⟩
  constructor
  · rintro ⟨w, hcw, hrlt⟩
    rw [evalIn_update_of_freshVar_le v w hc, evalIn_update_of_freshVar_le v w hm,
      evalIn_update_of_freshVar_le v w hr, Function.update_self, hmev] at hcw
    rw [evalIn_update_of_freshVar_le v w hr, evalIn_update_of_freshVar_le v w hm, hmev] at hrlt
    exact ((div_mod_eq_iff (q := w) hrlt).mpr (by rw [hcw]; ring)).2
  · intro hrem
    refine ⟨PATerm.evalIn v c / mod, ?_, ?_⟩
    · rw [evalIn_update_of_freshVar_le v _ hc, evalIn_update_of_freshVar_le v _ hm,
        evalIn_update_of_freshVar_le v _ hr, Function.update_self, hmev, ← hrem]
      calc PATerm.evalIn v c
        _ = mod * (PATerm.evalIn v c / mod) + PATerm.evalIn v c % mod :=
            (div_add_mod_pam _ mod).symm
        _ = PATerm.evalIn v c / mod * mod + PATerm.evalIn v c % mod := by ring
    · rw [evalIn_update_of_freshVar_le v _ hr, evalIn_update_of_freshVar_le v _ hm,
        hmev, ← hrem]
      exact mod_lt_pam _ hpos

end Arithmetic.PAM

end OpenTuring.ClassicalProof
