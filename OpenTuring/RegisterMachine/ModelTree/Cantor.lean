module
public import OpenTuring.RegisterMachine.ModelTree.Loops
public import OpenTuring.Arithmetic.Model.PA.CantorDynamics

/-! Traversal of the same Cantor edges in opposite directions. Neither the
physical register allocation nor a particular program tree is fixed here. -/

@[expose] public section
namespace OpenTuring.RegisterMachine.ModelTree.Loops
open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open _root_.FirstOrder _root_.FirstOrder.Language

variable {R : Nat} {A : Type*} [L_arith.Structure A]
    {root : ProgramTree R} {fallback : Program (Fin R) (Fin root.size)}
    {size : Nat} {l r : ProgramTree R}
    (hPA : A ⊨ PA) (hw : root.wellFormed = true)
include hPA

/-- Test a property of consecutive decoded coordinates in just the two
possible cases: a wrap and a move along the current diagonal. -/
theorem cantorEdge (P : A → A → A → A → Prop)
    (wrap : ∀ y, P (zeroA A) y (succA A y) (zeroA A))
    (next : ∀ x y, P (succA A x) y x (succA A y)) (q : A) :
    P (fstC A q) (sndC A q) (fstC A (succA A q)) (sndC A (succA A q)) := by
  have edge (x y : A) :
      P x y (fstC A (succA A (pairC A x y))) (sndC A (succA A (pairC A x y))) := by
    rcases pa_cases hPA x with rfl | ⟨x, rfl⟩
    · rw [← pa_pairC_wrap hPA, pa_fstC_pairC hPA, pa_sndC_pairC hPA]
      exact wrap y
    · rw [← pa_pairC_next hPA, pa_fstC_pairC hPA, pa_sndC_pairC hPA]
      exact next x y
  simpa only [pa_pairC_unpairC hPA] using edge (fstC A q) (sndC A q)

include hw
local notation "Z" => zeroA A
local notation "S" => succA A
local notation "Run" => SubExecA root fallback A

/-- Decode a counter from zero scratch values. The invariant counts remaining
fuel plus the Cantor code of the two scratch values. -/
theorem unpair (file : A → A → A → Fin R → A)
    (defined : ∀ {f g h : (Fin 2 → A) → A}, FiniteDefinableFunction L_arith A f →
      FiniteDefinableFunction L_arith A g → FiniteDefinableFunction L_arith A h →
      ∀ i, FiniteDefinableFunction L_arith A (fun x => file (f x) (g x) (h x) i))
    (stop : ∀ x y, Run (.node size l r) (file Z x y) .norm (file Z x y))
    (dec : ∀ n x y, Run l (file (S n) x y) .norm (file n x y))
    (wrap : ∀ n y, Run r (file n Z y) (.cont 1) (file n (S y) Z))
    (next : ∀ n x y, Run r (file n (S x) y) (.cont 1) (file n x (S y)))
    (w : A) : Run (.node size l r) (file w Z Z) .norm (file Z (fstC A w) (sndC A w)) := by
  let state := fun n q => file n (fstC A q) (sndC A q)
  suffices ran : Run (.node size l r) (state w Z) .norm (state Z (addA A Z w)) by
    simpa only [state, pa_fstC_zero hPA, pa_sndC_zero hPA, pa_zero_add hPA] using ran
  refine countdown hPA hw state ?_ (fun _ => stop _ _) ?_ w Z
  · intro f g hf hg
    exact defined hf ((pa_definableFun1_fstC hPA).comp hg) ((pa_definableFun1_sndC hPA).comp hg)
  · intro n q
    exact ⟨_, dec n _ _, cantorEdge hPA
      (fun x y u v => Run r (file n x y) (.cont 1) (file n u v)) (wrap n) (next n) q⟩

/-- Traverse Cantor edges backwards, crediting one unit per edge to the
accumulator. The initial accumulator need not be zero. -/
theorem pair (file : A → A → A → Fin R → A)
    (defined : ∀ {f g h : (Fin 2 → A) → A}, FiniteDefinableFunction L_arith A f →
      FiniteDefinableFunction L_arith A g → FiniteDefinableFunction L_arith A h →
      ∀ i, FiniteDefinableFunction L_arith A (fun x => file (f x) (g x) (h x) i))
    (stop : ∀ k, Run (.node size l r) (file Z Z k) .norm (file Z Z k))
    (inc : ∀ x y k, Run l (file x y k) .norm (file (S x) y k))
    (wrap : ∀ y k, Run r (file (S (S y)) Z k) (.cont 1) (file Z y (S k)))
    (next : ∀ x y k, Run r (file (S x) (S y) k) (.cont 1) (file (S x) y (S k)))
    (t s k : A) : Run (.node size l r)
      (file t s k) .norm (file Z Z (addA A k (pairC A t s))) := by
  let state := fun q a => file (fstC A q) (sndC A q) a
  suffices ran : Run (.node size l r)
      (state (pairC A t s) k) .norm (state Z (addA A k (pairC A t s))) by
    simpa only [state, pa_fstC_zero hPA, pa_sndC_zero hPA,
      pa_fstC_pairC hPA, pa_sndC_pairC hPA] using ran
  refine countdown hPA hw state ?_ ?_ ?_ (pairC A t s) k
  · intro f g hf hg
    exact defined ((pa_definableFun1_fstC hPA).comp hf) ((pa_definableFun1_sndC hPA).comp hf) hg
  · intro a
    simpa only [state, pa_fstC_zero hPA, pa_sndC_zero hPA] using stop a
  · intro q a
    exact ⟨_, inc _ _ a, cantorEdge hPA
      (fun x y u v => Run r (file (S u) v a) (.cont 1) (file x y (S a)))
      (fun y => wrap y a) (fun x y => next x y a) q⟩

end OpenTuring.RegisterMachine.ModelTree.Loops
