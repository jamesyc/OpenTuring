module
public import OpenTuring.Calculus.CGB2.Named.Semantics
public import OpenTuring.Calculus.CGB2.Semantics.GateHullEquivalence

/-! Witness hulls in the named presentation of the CGB2 gate. -/

@[expose] public section

namespace OpenTuring.Calculus.CGB2.Named.Semantics

open OpenTuring.ClassicalProof.Named OpenTuring.ClassicalProof.CGB2Iso
open OpenTuring.Calculus.CGB2.Primitive OpenTuring.Calculus.CGB2.Semantics
open OpenTuring.Calculus.CGB2.Semantics.Gate (Parameters Covered)
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

private theorem named_relation {V : Type} {mem : V → V → Prop} {R : V → V → Prop}
    (defined : OpenTuring.Calculus.CGB2.Semantics.DefRel mem R) :
    ∃ (p : FOFormula) (s : Nat → V), ∀ t,
      (∀ i, i ≠ 0 → i ≠ 1 → t i = s i) →
        (OpenTuring.Calculus.CGB2.Named.Semantics.eval mem p t ↔ R (t 1) (t 0)) := by
  obtain ⟨p, s, matrix⟩ := OpenTuring.Calculus.CGB2.Semantics.matrix_of_defRel defined
  refine ⟨named p, s ∘ sw, fun t same => ?_⟩
  have converted := matrix (t ∘ sw) (fun i hi => by
    have h0 : sw i ≠ 0 := fun h => (by omega : i ≠ 0) (sw_inj (by simpa only [sw_zero] using h))
    have h1 : sw i ≠ 1 := fun h => (by omega : i ≠ 1) (sw_inj (by simpa only [sw_one] using h))
    simpa only [Function.comp_apply, sw_invol] using same (sw i) h0 h1)
  exact (OpenTuring.Calculus.CGB2.Named.Semantics.eval_named mem p t).trans
    ((holds_code mem (t ∘ sw) p).symm.trans (by simpa only [Function.comp_apply, sw_zero, sw_one] using converted))

section Hull
variable {V : Type} [SetStructure V]
variable {p : FOFormula} {s : Nat → V} {R : V → V → Prop} {c : Nat}
variable (c0 : c ≠ 0) (c1 : c ≠ 1)
variable (matrix : ∀ t : Nat → V, @Parameters V c s t →
  (OpenTuring.Calculus.CGB2.Named.Semantics.eval (fun x y : V => x ∈ y) p t ↔ R (t 1) (t 0)))

include c0 matrix in
private theorem eval_hullB {t : Nat → V} (params : Parameters c s t) :
    OpenTuring.Calculus.CGB2.Named.Semantics.eval (fun x y : V => x ∈ y) (foHullB p c 0) t ↔ Covered R (t c) (t 1) := by
  classical
  have m (v : V) := matrix (OpenTuring.Store.set t 0 v) (Parameters.update params (.inl rfl) v)
  have m₂ (v w : V) := matrix (OpenTuring.Store.set (OpenTuring.Store.set t 0 v) 0 w)
    (Parameters.update (Parameters.update params (.inl rfl) v) (.inl rfl) w)
  simp only [foHullB, OpenTuring.Calculus.CGB2.Named.Semantics.eval, m, m₂, OpenTuring.Store.set, c0, Nat.one_ne_zero, ite_false, ite_true]
  unfold Covered
  grind

include c0 c1 in
private theorem eval_sub (t : Nat → V) :
    OpenTuring.Calculus.CGB2.Named.Semantics.eval (fun x y : V => x ∈ y) (foSub c 0 1) t ↔ t 1 ⊆ t 0 := by
  simp only [foSub, OpenTuring.Calculus.CGB2.Named.Semantics.eval, OpenTuring.Store.set, Ne.symm c0, Ne.symm c1, ite_false, ite_true]
  rfl

include c0 c1 matrix in
private theorem eval_hullS {t : Nat → V} (params : Parameters c s t) :
    OpenTuring.Calculus.CGB2.Named.Semantics.eval (fun x y : V => x ∈ y) (foHullS p c 0 1) t ↔
      ∀ x, x ⊆ t 0 → Covered R (t c) x := by
  have b (x : V) := eval_hullB c0 matrix (Parameters.update params (.inr (.inl rfl)) x)
  simp only [foHullS, OpenTuring.Calculus.CGB2.Named.Semantics.eval, eval_sub c0 c1, b, OpenTuring.Store.set, c1,
    Nat.zero_ne_one, ite_false, ite_true]

include c0 c1 matrix in
private theorem eval_hullP {t : Nat → V} (params : Parameters c s t) :
    OpenTuring.Calculus.CGB2.Named.Semantics.eval (fun x y : V => x ∈ y) (foHullP p c 0 1) t ↔ OpenTuring.GateModel.HullClosed R (t c) := by
  classical
  have a (z y : V) := eval_hullS c0 c1 matrix
    (Parameters.update (Parameters.update params (.inl rfl) z) (.inr (.inl rfl)) y)
  have m (z y : V) := matrix (OpenTuring.Store.set (OpenTuring.Store.set t 0 z) 1 y)
    (Parameters.update (Parameters.update params (.inl rfl) z) (.inr (.inl rfl)) y)
  simp only [foHullP, OpenTuring.Calculus.CGB2.Named.Semantics.eval, a, m, OpenTuring.Store.set, c0, c1, Nat.zero_ne_one,
    Nat.one_ne_zero, ite_false, ite_true]
  constructor
  · intro h z hz
    have bad : ¬∀ y, (∀ x, x ⊆ z → Covered R (t c) x) → ¬R y z :=
      fun failed => h z failed hz
    obtain ⟨y, cover, related⟩ : ∃ y, (∀ x, x ⊆ z → Covered R (t c) x) ∧ R y z := by
      simpa only [not_forall, not_imp, not_not, exists_prop] using bad
    exact ⟨⟨y, related⟩, cover⟩
  · intro h z failed hz
    obtain ⟨⟨y, related⟩, cover⟩ := h z hz
    exact failed y cover related

end Hull

/-- All definable relations have witness hulls in a model of the explicit
named hull schema. The matrix compiler handles its finite parameters. -/
theorem gateHull_of_axioms {V : Type} [SetStructure V] [Nonempty V]
    (valid : ∀ p, CGB2Ax p → ∀ s : Nat → V, eval (· ∈ ·) p s) : OpenTuring.GateModel.GateHull V := by
  classical
  apply OpenTuring.GateModel.GateHull.ofWitnessHulls
  intro R defined seed
  obtain ⟨p, s, meaning⟩ := named_relation (OpenTuring.Calculus.CGB2.Semantics.defRel_of_foundation defined)
  let c := p.freshVar + 2
  have c0 : c ≠ 0 := by dsimp [c]; omega
  have c1 : c ≠ 1 := by dsimp [c]; omega
  have fresh : p.usesVar c = false := p.usesVar_of_ge_freshVar (by dsimp [c]; omega)
  have matrix (t : Nat → V) (params : Parameters c s t) :
      OpenTuring.Calculus.CGB2.Named.Semantics.eval (fun x y : V => x ∈ y) p t ↔ R (t 1) (t 0) := by
    have restored := meaning (OpenTuring.Store.set t c (s c)) (fun i h0 h1 => by
      by_cases hc : i = c
      · simp [OpenTuring.Store.set, hc]
      · simpa only [OpenTuring.Store.set, hc, ite_false] using params i h0 h1 hc)
    have erased := OpenTuring.Calculus.CGB2.Named.Semantics.eval_fresh (fun x y : V => x ∈ y) p fresh t (s c)
    exact erased.symm.trans (by simpa [OpenTuring.Store.set, Ne.symm c0, Ne.symm c1] using restored)
  let t := OpenTuring.Store.set s 1 seed
  have params : Parameters c s t := Parameters.update (fun _ _ _ _ => rfl) (.inr (.inl rfl)) seed
  have hull := nd_gb2_hull (Γ := []) p c 0 1 fresh c0 c1
  have realized := OpenTuring.Calculus.CGB2.Named.Semantics.sound (fun x y : V => x ∈ y)
    valid hull t (fun _ h => by cases h)
  rw [OpenTuring.Calculus.CGB2.Named.Semantics.eval_ex] at realized
  obtain ⟨C, inside⟩ := realized
  rw [OpenTuring.Calculus.CGB2.Named.Semantics.eval_and] at inside
  have pc := Parameters.update params (.inr (.inr rfl)) C
  have closed := (eval_hullP c0 c1 matrix pc).mp inside.1
  have covered := (eval_hullB c0 matrix pc).mp inside.2
  refine ⟨C, ?_, ?_⟩
  · simpa [Covered, OpenTuring.Store.set, t, Ne.symm c1] using covered
  · simpa [OpenTuring.Store.set] using closed

end OpenTuring.Calculus.CGB2.Named.Semantics
