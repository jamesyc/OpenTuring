module

public import OpenTuring.Arithmetic.Model.CantorStack
public import OpenTuring.Arithmetic.Model.Iteration.FixedPoint

/-! Exact internal lengths of Cantor stack prefixes. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model.CantorStack

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model.Iteration

variable {A : Type} [L_arith.Structure A]

noncomputable abbrev Extension (length front tail : A) : Prop :=
  Iterates (sndC A) length front tail

variable (hPA : A ⊨ PA)
include hPA

theorem extension_defined {k : Nat} {length front tail : (Fin k → A) → A}
    (dn : FiniteDefinableFunction L_arith A length)
    (df : FiniteDefinableFunction L_arith A front)
    (dt : FiniteDefinableFunction L_arith A tail) :
    FiniteDefinable L_arith A (fun xs => Extension (length xs) (front xs) (tail xs)) :=
  Iteration.defined hPA (pa_definableFun1_sndC hPA) dn df dt

theorem extension_refl (stack : A) : Extension (zeroA A) stack stack :=
  Iteration.zero hPA stack

theorem extension_cons {length front tail : A} (value : A)
    (extended : Extension length front tail) :
    Extension (succA A length) (pairC A value front) tail := by
  have edge : Extension (ofNatA A 1) (pairC A value front) front :=
    BetaTraces.single hPA (pa_sndC_pairC hPA value front).symm
  simpa only [pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA] using
    Iteration.trans hPA edge extended

theorem extension_trans {firstLength secondLength front middle tail : A}
    (first : Extension firstLength front middle) (second : Extension secondLength middle tail) :
    Extension (addA A firstLength secondLength) front tail := Iteration.trans hPA first second

/-- A nonzero suffix prevents every preceding stack from being empty. -/
theorem extension_nonzero {length front tail : A}
    (nonzero : tail ≠ zeroA A) (extended : Extension length front tail) : front ≠ zeroA A := by
  intro empty
  obtain ⟨a, b, trace⟩ := extended
  apply nonzero
  exact BetaTraces.invariant hPA (R := fun x y => y = sndC A x)
    (P := fun x => x = zeroA A) ((FiniteDefinableFunction.proj 0).eq (.const (zeroA A)))
    (fun zero edge => by rw [zero, pa_sndC_zero hPA] at edge; exact edge) empty trace

theorem extension_last {length front tail : A}
    (extended : Extension (succA A length) front tail) :
    ∃ middle, Extension length front middle ∧ sndC A middle = tail := by
  obtain ⟨a, b, trace⟩ := extended
  obtain ⟨first, last⟩ := BetaTraces.last hPA trace
  exact ⟨betaA A a b length, ⟨a, b, first⟩, last.symm⟩

theorem extension_tail {length front tail : A}
    (extended : Extension (succA A length) front tail) :
    Extension length (sndC A front) tail :=
  Iteration.tail hPA (pa_definableFun1_sndC hPA) extended

end OpenTuring.Arithmetic.Model.CantorStack
