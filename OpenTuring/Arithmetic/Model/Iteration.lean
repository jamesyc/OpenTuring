module

public import OpenTuring.Arithmetic.BetaTraces.Segments

/-! Internally finite iteration of a definable arithmetic function.
The iteration length ranges over the whole PA model. The definition uses
the existing beta-coded traces rather than external natural-number lists.
-/

@[expose] public section
namespace OpenTuring.Arithmetic.Model.Iteration

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.BetaTraces

variable {A : Type*} [L_arith.Structure A]

/-- A model-coded iteration with the specified internal length and endpoints. -/
noncomputable def Iterates (f : A → A) (length first last : A) : Prop :=
  ∃ a b, Trace (fun x y => y = f x) length a b first last

variable (hPA : A ⊨ PA)
include hPA

/-- Uniform definability when an iteration also has an arithmetic parameter.
The parameter is part of the input; it need not be a fixed standard numeral. -/
theorem defined_parameter {f : A → A → A} (df : DefinableFun2 A f) {n : Nat}
    {parameter length first last : (Fin n → A) → A}
    (dp : FiniteDefinableFunction L_arith A parameter)
    (dn : FiniteDefinableFunction L_arith A length)
    (dx : FiniteDefinableFunction L_arith A first)
    (dy : FiniteDefinableFunction L_arith A last) :
    FiniteDefinable L_arith A
      (fun xs => Iterates (f (parameter xs)) (length xs) (first xs) (last xs)) := by
  have core : FiniteDefinable L_arith A (fun xs : Fin 4 → A =>
      Iterates (f (xs 0)) (xs 1) (xs 2) (xs 3)) := by
    apply FiniteDefinable.ex (R := fun (xs : Fin 4 → A) a =>
      ∃ b, Trace (fun x y => y = f (xs 0) x) (xs 1) a b (xs 2) (xs 3))
    apply FiniteDefinable.ex (R := fun (xs : Fin 5 → A) b =>
      Trace (fun x y => y = f (xs 0) x) (xs 1) (xs 4) b (xs 2) (xs 3))
    apply FiniteDefinable.and
    · exact (pa_definable_beta hPA (.proj 4) (.proj 5) (.const (zeroA A))).eq (.proj 2)
    · apply FiniteDefinable.and
      · apply FiniteDefinable.all (R := fun (xs : Fin 6 → A) i =>
          ltA A i (xs 1) →
            betaA A (xs 4) (xs 5) (succA A i) = f (xs 0) (betaA A (xs 4) (xs 5) i))
        exact (definable_lt.app₂ (.proj 6) (.proj 1)).imp
          ((pa_definable_beta hPA (.proj 4) (.proj 5) (definable_succ.comp (.proj 6))).eq
            (df.app₂ (.proj 0) (pa_definable_beta hPA (.proj 4) (.proj 5) (.proj 6))))
      · exact (pa_definable_beta hPA (.proj 4) (.proj 5) (.proj 1)).eq (.proj 3)
  exact core.app (fs := ![parameter, length, first, last])
    (Fin.cases dp (Fin.cases dn (Fin.cases dx (Fin.cases dy (fun i => i.elim0)))))

theorem defined {f : A → A} (df : DefinableFun1 A f) {n : Nat}
    {length first last : (Fin n → A) → A}
    (dn : FiniteDefinableFunction L_arith A length)
    (dx : FiniteDefinableFunction L_arith A first)
    (dy : FiniteDefinableFunction L_arith A last) :
    FiniteDefinable L_arith A
      (fun xs => Iterates f (length xs) (first xs) (last xs)) :=
  defined_parameter hPA (DefinableFun2.comp_right df) (.const (zeroA A)) dn dx dy

theorem zero {f : A → A} (x : A) : Iterates f (zeroA A) x x :=
  BetaTraces.refl hPA x

theorem zero_iff {f : A → A} {x y : A} :
    Iterates f (zeroA A) x y ↔ x = y := by
  constructor
  · rintro ⟨a, b, first, _, last⟩
    exact first.symm.trans last
  · rintro rfl
    exact zero hPA x

theorem trans {f : A → A} {n m x y z : A}
    (first : Iterates f n x y) (last : Iterates f m y z) :
    Iterates f (addA A n m) x z := by
  obtain ⟨a, b, first⟩ := first
  obtain ⟨c, d, last⟩ := last
  exact BetaTraces.trans hPA first last

theorem successor {f : A → A} {n x y : A} (ran : Iterates f n x y) :
    Iterates f (succA A n) x (f y) := by
  have edge : Iterates f (ofNatA A 1) y (f y) := BetaTraces.single hPA rfl
  simpa only [pa_ofNat_succ, pa_ofNat_zero, (basicLaws_of_model hPA).add_succ,
    (basicLaws_of_model hPA).add_zero] using trans hPA ran edge

/-- Definable total functions have internally coded iterations of every length. -/
theorem total {f : A → A} (df : DefinableFun1 A f) (n x : A) :
    ∃ y, Iterates f n x y := by
  have dp : Definable1 A (fun n => ∃ y, Iterates f n x y) :=
    FiniteDefinable.ex (defined hPA df (.proj 0) (.const x) (.proj 1))
  refine Definable1.induction hPA dp ?_ ?_ n
  · exact ⟨x, zero hPA x⟩
  · rintro n ⟨y, ran⟩
    exact ⟨f y, successor hPA ran⟩

/-- Two internally coded iterations of the same function agree at their end. -/
theorem unique {f : A → A} {n x y z : A}
    (first : Iterates f n x y) (last : Iterates f n x z) : y = z := by
  obtain ⟨a, b, tr⟩ := first
  obtain ⟨c, d, other⟩ := last
  have eq := shift_agree (R := fun x y => y = f x) hPA
    (fun h₁ h₂ => h₁.trans h₂.symm) tr tr.1 other n
    (by rw [pa_zero_add hPA]; exact pa_le_refl hPA _) (pa_le_refl hPA _)
  rwa [pa_zero_add hPA, tr.2.2, other.2.2] at eq

end OpenTuring.Arithmetic.Model.Iteration
