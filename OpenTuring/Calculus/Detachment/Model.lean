module

public import OpenTuring.Arithmetic.Model.Curried
public import OpenTuring.Arithmetic.Model.PA.Sequences

/-! Internally finite detachment proofs in arbitrary PA models.

The basis and binary constructor are client parameters. Proof lines are stored
in the library's beta sequences; line numbers need not be standard numerals.
-/

@[expose] public section
namespace OpenTuring.Calculus.Detachment.Model

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model

variable {A : Type} [L_arith.Structure A]

noncomputable def Step (imp : A → A → A) (basis : A → Prop) (a b i : A) : Prop :=
  basis (betaA A a b i) ∨ ∃ j k,
    ltA A j i ∧ ltA A k i ∧
      betaA A a b j = imp (betaA A a b k) (betaA A a b i)

noncomputable def Proves (imp : A → A → A) (basis : A → Prop) (goal : A) : Prop :=
  ∃ n a b, (∀ i, leA A i n → Step imp basis a b i) ∧ betaA A a b n = goal

variable (hPA : A ⊨ PA)
include hPA
variable {imp : A → A → A} {basis : A → Prop}

theorem step_defined (di : DefinableFun2 A imp) (db : Definable1 A basis) {n : Nat}
    {a b i : (Fin n → A) → A}
    (da : FiniteDefinableFunction L_arith A a)
    (dd : FiniteDefinableFunction L_arith A b)
    (dn : FiniteDefinableFunction L_arith A i) :
    FiniteDefinable L_arith A (fun xs => Step imp basis (a xs) (b xs) (i xs)) := by
  have core : FiniteDefinable L_arith A
      (fun xs : Fin 3 → A => Step imp basis (xs 0) (xs 1) (xs 2)) := by
    apply FiniteDefinable.or
    · exact db.comp (pa_definable_beta hPA (.proj 0) (.proj 1) (.proj 2))
    · apply FiniteDefinable.ex
      apply FiniteDefinable.ex
      exact (definable_lt.app₂ (.proj 3) (.proj 2)).and
        ((definable_lt.app₂ (.proj 4) (.proj 2)).and
          ((pa_definable_beta hPA (.proj 0) (.proj 1) (.proj 3)).eq
            (di.app₂ (pa_definable_beta hPA (.proj 0) (.proj 1) (.proj 4))
              (pa_definable_beta hPA (.proj 0) (.proj 1) (.proj 2)))))
  exact core.app (fs := ![a, b, i])
    (Fin.cases da (Fin.cases dd (Fin.cases dn (fun j => j.elim0))))

theorem proves_defined (di : DefinableFun2 A imp) (db : Definable1 A basis) :
    Definable1 A (Proves imp basis) := by
  apply FiniteDefinable.ex (R := fun (xs : Fin 1 → A) n => ∃ a b,
    (∀ i, leA A i n → Step imp basis a b i) ∧ betaA A a b n = xs 0)
  apply FiniteDefinable.ex
  apply FiniteDefinable.ex
  apply FiniteDefinable.and
  · apply FiniteDefinable.all
    exact (definable_le.app₂ (.proj 4) (.proj 1)).imp
      (step_defined hPA di db (.proj 2) (.proj 3) (.proj 4))
  · exact (pa_definable_beta hPA (.proj 2) (.proj 3) (.proj 1)).eq (.proj 0)

theorem base {goal : A} (allowed : basis goal) : Proves imp basis goal := by
  obtain ⟨a, b, _, last⟩ := pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A) goal
  refine ⟨zeroA A, a, b, ?_, last⟩
  intro i bounded
  have iz : i = zeroA A := pa_le_antisymm hPA bounded (pa_zero_le hPA i)
  rw [iz]
  exact Or.inl (last.symm ▸ allowed)

theorem step_congr {a b c d i : A}
    (agrees : ∀ j, leA A j i → betaA A c d j = betaA A a b j)
    (step : Step imp basis a b i) : Step imp basis c d i := by
  have here := agrees i (pa_le_refl hPA i)
  rcases step with ax | ⟨j, k, hj, hk, eq⟩
  · exact Or.inl (here.symm ▸ ax)
  · exact Or.inr ⟨j, k, hj, hk, by
      rw [agrees j ((pa_lt_iff_le_and_ne hPA).mp hj).1,
        agrees k ((pa_lt_iff_le_and_ne hPA).mp hk).1, here]
      exact eq⟩

theorem step_shift {a b c d i offset : A}
    (agrees : ∀ j, leA A j i → betaA A c d (addA A offset j) = betaA A a b j)
    (step : Step imp basis a b i) : Step imp basis c d (addA A offset i) := by
  have here := agrees i (pa_le_refl hPA i)
  rcases step with ax | ⟨j, k, hj, hk, eq⟩
  · exact Or.inl (here.symm ▸ ax)
  · have shifted {j : A} (lt : ltA A j i) : ltA A (addA A offset j) (addA A offset i) := by
      obtain ⟨r, hr⟩ := lt
      exact ⟨r, by rw [pa_add_assoc hPA, hr]⟩
    refine Or.inr ⟨addA A offset j, addA A offset k, shifted hj, shifted hk, ?_⟩
    rw [agrees j ((pa_lt_iff_le_and_ne hPA).mp hj).1,
      agrees k ((pa_lt_iff_le_and_ne hPA).mp hk).1, here]
    exact eq

/-- Concatenate two internally finite books and append their detachment. -/
theorem mp {premise conclusion : A}
    (major : Proves imp basis (imp premise conclusion)) (minor : Proves imp basis premise) :
    Proves imp basis conclusion := by
  obtain ⟨k₁, a₁, b₁, steps₁, last₁⟩ := major
  obtain ⟨k₂, a₂, b₂, steps₂, last₂⟩ := minor
  have before : ltA A k₁ (succA A k₁) :=
    (pa_lt_succ_iff_le hPA).mpr (pa_le_refl hPA k₁)
  obtain ⟨a₀, b₀, first, second⟩ :=
    pa_beta_splice hPA k₁ a₁ b₁ k₂ a₂ b₂ (succA A k₁)
      ((pa_lt_iff_le_and_ne hPA).mp before).1
      (fun same => ((pa_lt_iff_le_and_ne hPA).mp before).2 same |>.elim)
  let endIndex := addA A (succA A k₁) k₂
  obtain ⟨a, b, old, last⟩ := pa_beta_extend hPA a₀ b₀ (succA A endIndex) conclusion
  have leftBound : leA A k₁ endIndex :=
    pa_le_trans hPA ((pa_lt_iff_le_and_ne hPA).mp before).1 (pa_le_add_self_right ..)
  have unchanged (j : A) (hj : leA A j endIndex) : betaA A a b j = betaA A a₀ b₀ j :=
    old j ((pa_lt_succ_iff_le hPA).mpr hj)
  refine ⟨succA A endIndex, a, b, ?_, last⟩
  intro i bounded
  rcases (pa_le_succ_iff_le_or_eq hPA).mp bounded with earlier | rfl
  · rcases pa_le_total hPA i k₁ with left | right
    · exact step_congr hPA (fun j hj =>
        (unchanged j (pa_le_trans hPA hj (pa_le_trans hPA left leftBound))).trans
          (first j (pa_le_trans hPA hj left))) (steps₁ i left)
    · by_cases same : i = k₁
      · subst i
        exact step_congr hPA (fun j hj =>
          (unchanged j (pa_le_trans hPA hj leftBound)).trans (first j hj))
          (steps₁ k₁ (pa_le_refl hPA k₁))
      · have strict : ltA A k₁ i :=
          (pa_lt_iff_le_and_ne hPA).mpr ⟨right, fun eq => same eq.symm⟩
        obtain ⟨j, hj⟩ := strict
        have index : i = addA A (succA A k₁) j := by
          rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ, hj]
        have bound : leA A j k₂ := by
          rw [index] at earlier
          obtain ⟨r, hr⟩ := earlier
          rw [pa_add_assoc hPA] at hr
          exact ⟨r, pa_add_left_cancel hPA hr⟩
        rw [index]
        apply step_shift hPA (offset := succA A k₁) ?_ (steps₂ j bound)
        intro t ht
        have tb := pa_le_trans hPA ht bound
        have endBound : leA A (addA A (succA A k₁) t) endIndex := by
          obtain ⟨r, hr⟩ := tb
          exact ⟨r, by rw [pa_add_assoc hPA, hr]⟩
        exact (unchanged _ endBound).trans (second t tb)
  · refine Or.inr ⟨k₁, endIndex, (pa_lt_succ_iff_le hPA).mpr leftBound,
      (pa_lt_succ_iff_le hPA).mpr (pa_le_refl hPA endIndex), ?_⟩
    rw [unchanged k₁ leftBound, first k₁ (pa_le_refl hPA k₁), last₁,
      unchanged endIndex (pa_le_refl hPA endIndex), second k₂ (pa_le_refl hPA k₂), last₂, last]

/-- Eliminate a coded proof into any definable invariant closed under the rules. -/
theorem eliminate {P : A → Prop} (defined : Definable1 A P)
    (axioms : ∀ {x}, basis x → P x)
    (detach : ∀ {x y}, P (imp x y) → P x → P y)
    {goal : A} (proof : Proves imp basis goal) : P goal := by
  obtain ⟨n, a, b, steps, finish⟩ := proof
  have dp : Definable1 A (fun i => leA A i n → P (betaA A a b i)) :=
    (definable_le.app₂ (.proj 0) (.const n)).imp
      (defined.comp_fun (pa_definable_beta hPA (.const a) (.const b) (.proj 0)))
  have valid : ∀ i, leA A i n → P (betaA A a b i) := by
    refine pa_strong_induction hPA (P := fun i => leA A i n → P (betaA A a b i)) dp ?_
    intro i ih bounded
    have previous {j} (before : ltA A j i) : P (betaA A a b j) :=
      ih j before (pa_le_trans hPA ((pa_lt_iff_le_and_ne hPA).mp before).1 bounded)
    rcases steps i bounded with ax | ⟨j, k, hj, hk, eq⟩
    · exact axioms ax
    · have major := previous hj
      rw [eq] at major
      exact detach major (previous hk)
  exact finish ▸ valid n (pa_le_refl hPA n)

end OpenTuring.Calculus.Detachment.Model
