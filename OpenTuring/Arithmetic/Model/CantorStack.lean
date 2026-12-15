module

public import OpenTuring.Arithmetic.BetaTraces.Invariant
public import OpenTuring.Arithmetic.Model.PA.CantorDynamics

/-! Cantor-coded stacks with an arbitrary protected exterior.
The number of pushed entries ranges over the whole PA model. No property is
asserted about the exterior itself. This permits a separate sentinel discipline.
-/

@[expose] public section
namespace OpenTuring.Arithmetic.Model.CantorStack

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.BetaTraces

variable {A : Type} [L_arith.Structure A]

/-- A stack obtained from its exterior by internally many permitted pushes. -/
noncomputable def Above (P : A → Prop) (base stack : A) : Prop :=
  ∃ n a b, Trace (fun tail head => P (fstC A head) ∧ sndC A head = tail)
    n a b base stack

variable (hPA : A ⊨ PA)
include hPA

theorem defined {P : A → Prop} (dP : Definable1 A P) {k : Nat}
    {base stack : (Fin k → A) → A}
    (db : FiniteDefinableFunction L_arith A base)
    (ds : FiniteDefinableFunction L_arith A stack) :
    FiniteDefinable L_arith A (fun xs => Above P (base xs) (stack xs)) := by
  have core : Definable2 A (Above P) := by
    apply FiniteDefinable.ex (R := fun (xs : Fin 2 → A) n => ∃ a b,
      Trace (fun tail head => P (fstC A head) ∧ sndC A head = tail)
        n a b (xs 0) (xs 1))
    apply FiniteDefinable.ex
    apply FiniteDefinable.ex
    apply FiniteDefinable.and
    · exact (pa_definable_beta hPA (.proj 3) (.proj 4) (.const (zeroA A))).eq (.proj 0)
    · apply FiniteDefinable.and
      · apply FiniteDefinable.all
        exact (definable_lt.app₂ (.proj 5) (.proj 2)).imp
          ((dP.comp ((pa_definableFun1_fstC hPA).comp
              (pa_definable_beta hPA (.proj 3) (.proj 4) (definable_succ.comp (.proj 5))))).and
            (((pa_definableFun1_sndC hPA).comp
              (pa_definable_beta hPA (.proj 3) (.proj 4) (definable_succ.comp (.proj 5)))).eq
                (pa_definable_beta hPA (.proj 3) (.proj 4) (.proj 5))))
      · exact (pa_definable_beta hPA (.proj 3) (.proj 4) (.proj 2)).eq (.proj 1)
  exact core.app₂ db ds

theorem refl (P : A → Prop) (base : A) : Above P base base := by
  obtain ⟨a, b, trace⟩ := BetaTraces.refl (R := fun tail head =>
    P (fstC A head) ∧ sndC A head = tail) hPA base
  exact ⟨zeroA A, a, b, trace⟩

theorem push {P : A → Prop} {base stack value : A}
    (permitted : P value) (above : Above P base stack) :
    Above P base (pairC A value stack) := by
  obtain ⟨n, a, b, trace⟩ := above
  obtain ⟨c, d, edge⟩ := BetaTraces.single (R := fun tail head =>
    P (fstC A head) ∧ sndC A head = tail) hPA
      (show P (fstC A (pairC A value stack)) ∧ sndC A (pairC A value stack) = stack by
        simpa only [pa_fstC_pairC hPA, pa_sndC_pairC hPA] using And.intro permitted (Eq.refl stack))
  obtain ⟨e, f, joined⟩ := BetaTraces.trans hPA trace edge
  exact ⟨addA A n (ofNatA A 1), e, f, joined⟩

/-- Popping either exposes a permitted item or reaches the protected exterior. -/
theorem pop {P : A → Prop} {base stack : A} (above : Above P base stack) :
    stack = base ∨ P (fstC A stack) ∧ Above P base (sndC A stack) := by
  obtain ⟨n, a, b, trace⟩ := above
  rcases pa_cases hPA n with rfl | ⟨n, rfl⟩
  · exact Or.inl (trace.2.2.symm.trans trace.1)
  · obtain ⟨initialSegment, permitted, tail⟩ := BetaTraces.last hPA trace
    exact Or.inr ⟨permitted, n, a, b, tail.symm ▸ initialSegment⟩

theorem nonzero {P : A → Prop} {base stack : A}
    (base_ne : base ≠ zeroA A) (above : Above P base stack) : stack ≠ zeroA A := by
  obtain ⟨n, a, b, trace⟩ := above
  apply BetaTraces.invariant hPA (P := fun value : A => value ≠ zeroA A)
    ((FiniteDefinableFunction.proj 0).eq (.const (zeroA A))).not
    (fun {x y} hx step hy => hx ?_) base_ne trace
  rw [hy, pa_sndC_zero hPA] at step
  exact step.2.symm

end OpenTuring.Arithmetic.Model.CantorStack
