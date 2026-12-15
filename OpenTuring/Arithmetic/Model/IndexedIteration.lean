module
public import OpenTuring.Arithmetic.Model.Iteration

/-! Internally finite iteration of an index-dependent definable function.
The construction reuses ordinary model iteration on a Cantor-coded pair of
the current index and value. Its projected beta sequence remains an
arithmetically definable function on the original carrier. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Model.IndexedIteration
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.FirstOrder
variable {A : Type*} [L_arith.Structure A]

noncomputable def stepWithIndex (f : A → A → A) (code : A) : A :=
  pairC A (succA A (fstC A code)) (f (fstC A code) (sndC A code))

theorem stepWithIndex_defined (hPA : A ⊨ PA) {f : A → A → A}
    (defined : DefinableFun2 A f) : DefinableFun1 A (stepWithIndex f) :=
  (pa_definableFun2_pairC hPA).app₂
    (definable_succ.comp (pa_definableFun1_fstC hPA))
    (defined.app₂ (pa_definableFun1_fstC hPA) (pa_definableFun1_sndC hPA))

theorem exists_sequence (hPA : A ⊨ PA) {f : A → A → A}
    (defined : DefinableFun2 A f) (length first : A) :
    ∃ cursor : A → A, DefinableFun1 A cursor ∧ cursor (zeroA A) = first ∧
      ∀ i, ltA A i length → cursor (succA A i) = f i (cursor i) := by
  obtain ⟨last,a,b,before,edges,_⟩ := Iteration.total hPA
    (stepWithIndex_defined hPA defined) length (pairC A (zeroA A) first)
  let cursor := fun i => sndC A (betaA A a b i)
  have code_index : ∀ i, leA A i length → fstC A (betaA A a b i) = i := by
    have dp : Definable1 A (fun i => leA A i length → fstC A (betaA A a b i) = i) :=
      (FiniteDefinable.app₂ definable_le (.proj 0) (.const length)).imp
        (((pa_definableFun1_fstC hPA).comp (DefinableFun1.beta hPA a b)).eq (.proj 0))
    apply Definable1.induction hPA dp
    · intro _
      rw [before,pa_fstC_pairC hPA]
    · intro i ih bound
      have below : ltA A i length := pa_lt_of_lt_of_le hPA
        ((pa_lt_succ_iff_le hPA).mpr (pa_le_refl hPA i)) bound
      rw [edges i below,stepWithIndex,pa_fstC_pairC hPA,
        ih ((pa_lt_iff_le_and_ne hPA).mp below).1]
  refine ⟨cursor,(pa_definableFun1_sndC hPA).comp (DefinableFun1.beta hPA a b),?_,?_⟩
  · dsimp only [cursor]
    rw [before,pa_sndC_pairC hPA]
  · intro i below
    dsimp only [cursor]
    rw [edges i below,stepWithIndex,pa_sndC_pairC hPA,
      code_index i ((pa_lt_iff_le_and_ne hPA).mp below).1]

end OpenTuring.Arithmetic.Model.IndexedIteration
