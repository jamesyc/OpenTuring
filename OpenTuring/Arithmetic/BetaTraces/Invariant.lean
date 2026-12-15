module

public import OpenTuring.Arithmetic.BetaTraces
public import OpenTuring.Arithmetic.Model.Curried

/-! Definable invariants of internally finite beta-coded traces. -/

@[expose] public section
namespace OpenTuring.Arithmetic.BetaTraces

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

/-- Induction is performed on the line number inside the PA model. -/
theorem invariant {R : A → A → Prop} {P : A → Prop}
    (defined : Definable1 A P)
    (preserves : ∀ {x y}, P x → R x y → P y)
    {n a b first last : A} (initial : P first)
    (trace : Trace R n a b first last) : P last := by
  obtain ⟨start, steps, finish⟩ := trace
  have dp : Definable1 A (fun i => leA A i n → P (betaA A a b i)) :=
    (definable_le.app₂ (.proj 0) (.const n)).imp
      (defined.comp_fun (pa_definable_beta hPA (.const a) (.const b) (.proj 0)))
  have valid := Definable1.induction hPA dp
    (fun _ => start.symm ▸ initial) (fun i ih bounded => by
      obtain ⟨remainder, sum⟩ := bounded
      have below : ltA A i n := ⟨remainder, by
        rw [(basicLaws_of_model hPA).add_succ, ← pa_succ_add hPA]
        exact sum⟩
      exact preserves (ih ((pa_lt_iff_le_and_ne hPA).mp below).1) (steps i below))
  exact finish ▸ valid n (pa_le_refl hPA n)

/-- A prefix uses the same beta sequence and its value at the cut. -/
theorem initial_segment {R : A → A → Prop} {n a b first last cut : A}
    (trace : Trace R n a b first last) (bounded : leA A cut n) :
    Trace R cut a b first (betaA A a b cut) :=
  ⟨trace.1, fun i hi => trace.2.1 i (pa_lt_of_lt_of_le hPA hi bounded), rfl⟩

/-- Every positive internally finite trace has a final edge and a prefix. -/
theorem last {R : A → A → Prop} {n a b first finish : A}
    (trace : Trace R (succA A n) a b first finish) :
    Trace R n a b first (betaA A a b n) ∧ R (betaA A a b n) finish := by
  have below : ltA A n (succA A n) :=
    (pa_lt_succ_iff_le hPA).mpr (pa_le_refl hPA n)
  refine ⟨initial_segment hPA trace ((pa_lt_iff_le_and_ne hPA).mp below).1, ?_⟩
  exact trace.2.2 ▸ trace.2.1 n below

end OpenTuring.Arithmetic.BetaTraces
