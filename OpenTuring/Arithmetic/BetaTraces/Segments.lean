/-
Copyright (c) 2026 Google LLC. All rights reserved.
Generalized from the packed and register-machine trace proofs under the
Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Arithmetic.BetaTraces
public import OpenTuring.Arithmetic.Model.Curried

/-! Suffixes and agreement for internally finite traces. The relation need
not be definable: induction is only on coding and equality of β-entries. -/

@[expose] public section
namespace OpenTuring.Arithmetic.BetaTraces
open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

/-- Code a definable function on an inclusive internal interval. -/
theorem tabulate {f : A → A} (df : DefinableFun1 A f) (n : A) :
    ∃ a b, ∀ j, leA A j n → betaA A a b j = f j := by
  have defined : Definable1 A (fun t => ∃ a b, ∀ j, leA A j t → betaA A a b j = f j) := by
    have body : FiniteDefinable L_arith A (fun xs : Fin 3 → A =>
        ∀ j, leA A j (xs 0) → betaA A (xs 1) (xs 2) j = f j) :=
      FiniteDefinable.all ((definable_le.app₂ (.proj 3) (.proj 0)).imp
        ((pa_definable_beta hPA (.proj 1) (.proj 2) (.proj 3)).eq
          (FiniteDefinableFunction.comp df (.proj 3))))
    exact FiniteDefinable.ex (FiniteDefinable.ex body)
  refine Definable1.induction hPA defined ?_ ?_ n
  · obtain ⟨a, b, _, start⟩ := pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) (f (zeroA A))
    exact ⟨a, b, fun j hj => by rw [pa_le_antisymm hPA hj (pa_zero_le hPA j), start]⟩
  · rintro t ⟨a, b, old⟩
    obtain ⟨c, d, keep, last⟩ := pa_beta_extend hPA a b (succA A t) (f (succA A t))
    refine ⟨c, d, fun j hj => ?_⟩
    rcases (pa_le_succ_iff_le_or_eq hPA).mp hj with le | rfl
    · exact (keep j ((pa_lt_succ_iff_le hPA).mpr le)).trans (old j le)
    · exact last

private theorem succ_le {j m : A} (hj : ltA A j m) : leA A (succA A j) m := by
  obtain ⟨r, hr⟩ := hj
  exact ⟨r, by rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ, hr]⟩

variable {R : A → A → Prop}

/-- Cut a trace at an arbitrary model-valued offset, rebasing its suffix at zero. -/
theorem suffix {n a b first last i m : A}
    (tr : Trace R n a b first last) (cut : addA A i m = n) :
    ∃ c d, Trace R m c d (betaA A a b i) last := by
  obtain ⟨c, d, atIndex⟩ := tabulate hPA
    ((DefinableFun1.beta hPA a b).comp (DefinableFun1.add_left i)) m
  refine ⟨c, d, ?_, fun j hj => ?_, ?_⟩
  · rw [atIndex _ (pa_zero_le hPA m), (basicLaws_of_model hPA).add_zero]
  · have before : ltA A (addA A i j) n := by
      obtain ⟨r, hr⟩ := hj
      exact ⟨r, by rw [pa_add_assoc hPA, hr, cut]⟩
    rw [atIndex _ ((pa_lt_iff_le_and_ne hPA).mp hj).1, atIndex _ (succ_le hPA hj),
      (basicLaws_of_model hPA).add_succ]
    exact tr.2.1 _ before
  · rw [atIndex _ (pa_le_refl hPA m), cut, tr.2.2]

/-- Split off the first edge of a positive-length trace. -/
theorem uncons {n a b first last : A} (tr : Trace R (succA A n) a b first last) :
    ∃ mid c d, R first mid ∧ Trace R n c d mid last := by
  have cut : addA A (ofNatA A 1) n = succA A n := by
    rw [pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
  obtain ⟨c, d, tail⟩ := suffix hPA tr cut
  have edge := tr.2.1 _ ((pa_lt_succ_iff_le hPA).mpr (pa_zero_le hPA n))
  rw [tr.1] at edge
  exact ⟨_, c, d, edge, tail⟩

variable (det : ∀ {x y z}, R x y → R x z → y = z)
include det

/-- Deterministic traces agree throughout their overlap. -/
theorem shift_agree {k a b first last i m c d mid finish : A}
    (tr : Trace R k a b first last) (atCut : betaA A a b i = mid)
    (other : Trace R m c d mid finish) :
    ∀ j, leA A (addA A i j) k → leA A j m →
      betaA A a b (addA A i j) = betaA A c d j := by
  have defined : Definable1 A (fun j =>
      leA A (addA A i j) k → leA A j m → betaA A a b (addA A i j) = betaA A c d j) := by
    have add := DefinableFun1.add_left i
    exact (Definable1.comp2 Definable2.le add (DefinableFun1.const k)).imp
      ((Definable1.comp2 Definable2.le DefinableFun1.id (DefinableFun1.const m)).imp
        (Definable1.eq_funs ((DefinableFun1.beta hPA a b).comp add)
          (DefinableFun1.beta hPA c d)))
  refine Definable1.induction hPA defined ?_ ?_
  · intro _ _; rw [(basicLaws_of_model hPA).add_zero, atCut, other.1]
  · intro j ih hk hm
    rw [(basicLaws_of_model hPA).add_succ] at hk ⊢
    have left := pa_lt_of_lt_of_le hPA ((pa_lt_succ_iff_le hPA).mpr (pa_le_refl hPA _)) hk
    have right := pa_lt_of_lt_of_le hPA ((pa_lt_succ_iff_le hPA).mpr (pa_le_refl hPA _)) hm
    have agree := ih ((pa_lt_iff_le_and_ne hPA).mp left).1 ((pa_lt_iff_le_and_ne hPA).mp right).1
    exact det (tr.2.1 _ left) (agree.symm ▸ other.2.1 j right)

/-- An absorbing state persists along a deterministic trace. -/
theorem fixed_suffix {m a b first last i h : A} (tr : Trace R m a b first last)
    (atCut : betaA A a b i = h) (loop : R h h) :
    ∀ j, leA A (addA A i j) m → betaA A a b (addA A i j) = h := by
  intro j limit
  obtain ⟨c, d, same⟩ := tabulate hPA (DefinableFun1.const h) j
  have constant : Trace R j c d h h := by
    refine ⟨same _ (pa_zero_le hPA _), fun t ht => ?_, same _ (pa_le_refl hPA _)⟩
    rw [same t ((pa_lt_iff_le_and_ne hPA).mp ht).1, same _ (succ_le hPA ht)]
    exact loop
  exact (shift_agree (R := R) hPA det tr atCut constant j limit (pa_le_refl hPA _)).trans constant.2.2

/-- A segment ending away from the absorbing endpoint fits into the remaining
budget. Positive length forces a strict decrease, even for a cycle. -/
theorem advance {k a b first h i budget m c d mid finish : A}
    (tr : Trace R k a b first h) (loop : R h h) (cut : addA A i budget = k)
    (atCut : betaA A a b i = mid) (other : Trace R m c d mid finish) (live : finish ≠ h) :
    ∃ e, addA A m e = budget ∧ addA A (addA A i m) e = k ∧
      betaA A a b (addA A i m) = finish ∧ (m ≠ zeroA A → ltA A e budget) := by
  have agree := shift_agree (R := R) hPA det tr atCut other
  rcases pa_le_total hPA m budget with ⟨e, sum⟩ | ⟨r, sum⟩
  · have fits : addA A (addA A i m) e = k := by rw [pa_add_assoc hPA, sum, cut]
    refine ⟨e, sum, fits, (agree m ⟨e, fits⟩ (pa_le_refl hPA _)).trans other.2.2, fun pos => ?_⟩
    rcases pa_cases hPA m with rfl | ⟨u, rfl⟩
    · exact (pos rfl).elim
    · exact ⟨u, by rw [pa_add_comm hPA, sum]⟩
  · have stop := agree budget (by rw [cut]; exact pa_le_refl hPA _) ⟨r, sum⟩
    rw [cut, tr.2.2] at stop
    have same := fixed_suffix (R := R) hPA det other stop.symm loop r (by rw [sum]; exact pa_le_refl hPA _)
    rw [sum, other.2.2] at same
    exact (live same).elim

end OpenTuring.Arithmetic.BetaTraces
