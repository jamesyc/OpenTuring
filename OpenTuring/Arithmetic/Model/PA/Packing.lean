module

public import OpenTuring.Arithmetic.Model.PA.Pairing

/-! Finite external prefixes on a model-valued Cantor stack.
The prefix length is standard; the entries and exterior need not be. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model

open _root_.FirstOrder _root_.FirstOrder.Language
open OpenTuring.FirstOrder

variable {A : Type*} [L_arith.Structure A]

/-- Pack in stack order, with the first element outermost. -/
noncomputable abbrev packListC (values : List A) (exterior : A) : A :=
  values.foldr (pairC A) exterior

theorem packListC_append (first last : List A) (base : A) :
    packListC (first ++ last) base = packListC first (packListC last base) :=
  List.foldr_append

/-- Transport an invariant through a prefix. The index counts pushes, not
the total depth of the exterior. Only elements of the prefix need be admitted. -/
theorem packListC_invariant {P : A → A → Prop} (values : List A) {exterior : A}
    (start : P (zeroA A) exterior)
    (push : ∀ x ∈ values, ∀ {k w}, P k w → P (succA A k) (pairC A x w)) :
    P (ofNatA A values.length) (packListC values exterior) := by
  induction values with
  | nil => exact start
  | cons x xs ih =>
    exact push x List.mem_cons_self
      (ih fun y hy => push y (List.mem_cons_of_mem _ hy))

/-- Each entry and the exterior may depend on the same argument tuple.
The external index type and the arithmetic model have independent universes. -/
theorem pa_packListC_map_defined (hPA : A ⊨ PA) {n : Nat} {ι : Type*}
    (indices : List ι) (f : ι → (Fin n → A) → A)
    (df : ∀ i, FiniteDefinableFunction L_arith A (f i))
    {exterior : (Fin n → A) → A}
    (de : FiniteDefinableFunction L_arith A exterior) :
    FiniteDefinableFunction L_arith A
      (fun xs => packListC (indices.map (fun i => f i xs)) (exterior xs)) := by
  induction indices with
  | nil => exact de
  | cons i rest ih => exact (pa_definableFun2_pairC hPA).app₂ (df i) ih

/-- The constant-prefix case, with a definable exterior. -/
theorem pa_packListC_defined (hPA : A ⊨ PA) (values : List A) {n : Nat}
    {exterior : (Fin n → A) → A}
    (de : FiniteDefinableFunction L_arith A exterior) :
    FiniteDefinableFunction L_arith A (fun xs => packListC values (exterior xs)) := by
  simpa only [List.map_id'] using
    pa_packListC_map_defined hPA values (fun x _ => x) (fun x => .const x) de

end OpenTuring.Arithmetic.Model
