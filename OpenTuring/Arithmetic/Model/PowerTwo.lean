/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import OpenTuring.Arithmetic.Model.Iteration

/-! Powers of two in a model of Peano arithmetic, defined by a coded doubling trace. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.FirstOrder

/-- Specification of `p = 2 ^ n` via a `β`-sequence of doubling steps. -/
def pow2Spec (A : Type) [L_arith.Structure A] (n p : A) : Prop :=
  Iteration.Iterates (mulA A (ofNatA A 2)) n (ofNatA A 1) p

section ClassicalPow2

open Classical in
/-- Binary exponential `2^n` inside any `L_arith`-structure (defined via `β`-sequences). -/
noncomputable def pow2A (A : Type) [L_arith.Structure A] (n : A) : A :=
  if h : ∃ p : A, pow2Spec A n p then Classical.choose h else zeroA A

end ClassicalPow2

section BetaPow2PA

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA
omit hPA in
private theorem doubling_defined : DefinableFun1 A (mulA A (ofNatA A 2)) :=
  DefinableFun1.app2 DefinableFun2.mul (.const (ofNatA A 2)) .id

private theorem pa_definable2_pow2Spec : Definable2 A (pow2Spec A) :=
  Iteration.defined hPA doubling_defined (.proj 0) (.const (ofNatA A 1)) (.proj 1)

theorem pa_pow2_exists (n : A) : ∃ p : A, pow2Spec A n p :=
  Iteration.total hPA doubling_defined n (ofNatA A 1)

theorem pa_pow2_uniq {n p₁ p₂ : A} (h1 : pow2Spec A n p₁) (h2 : pow2Spec A n p₂) : p₁ = p₂ :=
  Iteration.unique hPA h1 h2

theorem pa_pow2Spec_pow2 (n : A) : pow2Spec A n (pow2A A n) := by
  have hex := pa_pow2_exists hPA n
  simpa only [pow2A, dite_eq_left hex] using Classical.choose_spec hex

theorem pa_pow2_of_spec {n p : A} (h : pow2Spec A n p) : pow2A A n = p :=
  pa_pow2_uniq hPA (pa_pow2Spec_pow2 hPA n) h

theorem pa_pow2_zero : pow2A A (zeroA A) = ofNatA A 1 :=
  pa_pow2_of_spec hPA (Iteration.zero hPA _)

theorem pa_pow2_succ (n : A) : pow2A A (succA A n) = mulA A (ofNatA A 2) (pow2A A n) :=
  pa_pow2_of_spec hPA (Iteration.successor hPA (pa_pow2Spec_pow2 hPA n))

theorem pa_definableFun1_pow2 : DefinableFun1 A (pow2A A) := by
  exact Definable2.equiv (fun n p =>
    ⟨fun hp => hp ▸ pa_pow2Spec_pow2 hPA n, pa_pow2_of_spec hPA⟩) (pa_definable2_pow2Spec hPA)

theorem pa_pow2_pos (n : A) : ltA A (zeroA A) (pow2A A n) := by
  refine pa_induction hPA (P := fun n => ltA A (zeroA A) (pow2A A n)) ?_ ?_ ?_ n
  · exact Definable1.comp2 Definable2.lt (DefinableFun1.const (zeroA A)) (pa_definableFun1_pow2 hPA)
  · rw [pa_pow2_zero hPA]; exact ⟨zeroA A, by rw [pa_zero_add hPA]; rfl⟩
  · intro k hk
    rw [pa_pow2_succ hPA]
    rcases hk with ⟨w, hw⟩
    refine ⟨addA A w (succA A w), ?_⟩
    have h2 : ofNatA A 2 = succA A (succA A (zeroA A)) := rfl
    rw [← hw, pa_zero_add hPA, h2, pa_succ_mul hPA, pa_succ_mul hPA, pa_zero_mul hPA,
      pa_zero_add hPA,
      pa_zero_add hPA, pa_succ_add hPA, (basicLaws_of_model hPA).add_succ]

end BetaPow2PA

end OpenTuring.Arithmetic.Model
