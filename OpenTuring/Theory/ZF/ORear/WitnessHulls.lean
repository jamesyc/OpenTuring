module

public import OpenTuring.ClassicalProof.Named.Hilbert
public import OpenTuring.ClassicalProof.Named.Semantics

/-! Semantics of the CGB2 matrix in a membership structure. Its clauses say
that hull members have predecessors and yield witnesses for subsets. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear
open OpenTuring.ClassicalProof.Named

variable {V : Type u} (E : V → V → Prop)

/-- The parameter assignment for a two-variable matrix leaves slots 0, 1 and
2 available for the target, source, and witness hull. -/
def Parameters (s t : Nat → V) : Prop := ∀ i, 3 ≤ i → t i = s i

private theorem parameter_update {s t : Nat → V} (hh : Parameters s t) {j : Nat}
    (hj : j < 3) (v : V) : Parameters s (Function.update t j v) := by
  intro i hi
  rw [Function.update_of_ne (show i ≠ j by omega)]
  exact hh i hi

def Covered (R : V → V → Prop) (C x : V) : Prop :=
  (∃ y, R x y) → ∃ y, E y C ∧ R x y

def HullClosed (R : V → V → Prop) (C : V) : Prop :=
  ∀ z, E z C → (∃ p, R p z) ∧
    ∀ x, (∀ w, E w x → E w z) → Covered E R C x

def WitnessHull (R : V → V → Prop) (seed C : V) : Prop :=
  Covered E R C seed ∧ HullClosed E R C

variable {E} {s : Nat → V} {φ : FOFormula} {R : V → V → Prop}

private theorem holds_hullB
    (matrix : ∀ t, Parameters s t → (Holds E t φ ↔ R (t 1) (t 0)))
    {t : Nat → V} (hp : Parameters s t) :
    Holds E t (foHullB φ 2 0) ↔ Covered E R (t 2) (t 1) := by
  classical
  have mat (a : V) := matrix (Function.update t 0 a) (parameter_update hp (by decide) a)
  simp only [foHullB, FOFormula.not, Holds]
  have mat2 (a y : V) := matrix (Function.update (Function.update t 0 a) 0 y)
    (parameter_update (parameter_update hp (by decide) a) (by decide) y)
  simp only [Function.update_idem] at mat2 ⊢
  simp only [mat, Function.update_self, Function.update_of_ne (by decide : 1 ≠ 0),
    Function.update_of_ne (by decide : 2 ≠ 0)]
  unfold Covered
  grind

private theorem holds_hullS
    (matrix : ∀ t, Parameters s t → (Holds E t φ ↔ R (t 1) (t 0)))
    {t : Nat → V} (hp : Parameters s t) :
    Holds E t (foHullS φ 2 0 1) ↔
      ∀ x, (∀ w, E w x → E w (t 0)) → Covered E R (t 2) x := by
  simp only [foHullS, Holds, foSub]
  apply forall_congr'; intro x
  rw [holds_hullB matrix (parameter_update hp (by decide) x)]
  simp [Function.update_of_ne]

private theorem holds_hullP
    (matrix : ∀ t, Parameters s t → (Holds E t φ ↔ R (t 1) (t 0)))
    {t : Nat → V} (hp : Parameters s t) :
    Holds E t (foHullP φ 2 0 1) ↔ HullClosed E R (t 2) := by
  classical
  simp only [foHullP, FOFormula.not, Holds]
  unfold HullClosed
  apply forall_congr'; intro z
  let tz := Function.update t 0 z
  have pz : Parameters s tz := parameter_update hp (by decide) z
  have hs (u : V) := holds_hullS matrix (parameter_update (j := 1) pz (by decide) u)
  have hm (u : V) := matrix (Function.update tz 1 u) (parameter_update pz (by decide) u)
  dsimp only [tz] at hs hm
  simp only [hs, hm, Function.update_self, Function.update_of_ne (by decide : 0 ≠ 1),
    Function.update_of_ne (by decide : 2 ≠ 1), Function.update_of_ne (by decide : 2 ≠ 0)]
  grind

/-- The verified CGB2 axiom supplies the unpointed hull condition for
any formula defining a relation with the given parameters. -/
theorem witnessHulls_of_cgb2
    (model : ∀ p, CGB2Ax p → ∀ t : Nat → V, Holds E t p)
    (fresh : φ.usesVar 2 = false)
    (matrix : ∀ t, Parameters s t → (Holds E t φ ↔ R (t 1) (t 0))) (seed : V) :
    ∃ C, WitnessHull E R seed C := by
  let t := Function.update s 1 seed
  have ht : Parameters s t := parameter_update (fun _ _ => rfl) (by decide) seed
  have h := nd_sound E model (nd_gb2_hull (Γ := []) φ 2 0 1 fresh (by decide) (by decide)) t
    (by simp)
  obtain ⟨C, hC⟩ := (holds_ex E _ _ _).mp h
  have hh := (holds_and E _ _ _).mp hC
  have hp := parameter_update (j := 2) ht (by decide) C
  refine ⟨C, ?_, ?_⟩
  · simpa [t, Function.update_of_ne] using (holds_hullB matrix hp).mp hh.2
  · simpa using (holds_hullP matrix hp).mp hh.1

end OpenTuring.Theory.ZF.ORear
