module
public import OpenTuring.Calculus.CGB2.Semantics.Logic
public import OpenTuring.SetTheory.GateModel.Hull
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Semantics.Gate
open OpenTuring.Calculus.CGB2
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V]

/-- Only the two matrix arguments and its fresh hull variable may change. -/
def Parameters (a : Nat) (s t : Nat → V) : Prop :=
  ∀ i, i ≠ 0 → i ≠ 1 → i ≠ a → t i = s i

omit [SetStructure V] in
theorem Parameters.update {a j : Nat} {s t : Nat → V}
    (hp : Parameters a s t) (slot : j = 0 ∨ j = 1 ∨ j = a) (v : V) :
    Parameters a s (OpenTuring.Store.set t j v) := by
  intro i h0 h1 ha
  have different : i ≠ j := by rcases slot with rfl | rfl | rfl <;> assumption
  simpa only [OpenTuring.Store.set, different, ite_false] using hp i h0 h1 ha

def Covered (R : V → V → Prop) (C x : V) : Prop :=
  (∃ y, R x y) → ∃ y ∈ C, R x y

variable {a : Nat} {s : Nat → V} {R : V → V → Prop}
variable (a0 : a ≠ 0) (a1 : a ≠ 1)
variable (matrix : ∀ t : Nat → V, Parameters a s t → (Holds (fun x y : V => x ∈ y) t a ↔ R (t 1) (t 0)))

include a0 matrix in
private theorem holds_HB {t : Nat → V} (hp : Parameters a s t) :
    Holds (fun x y : V => x ∈ y) t (cHB a 0) ↔ Covered R (t a) (t 1) := by
  classical
  have mat (v : V) := matrix (OpenTuring.Store.set t 0 v) (Parameters.update hp (.inl rfl) v)
  have mat2 (v w : V) := matrix (OpenTuring.Store.set (OpenTuring.Store.set t 0 v) 0 w)
    (Parameters.update (Parameters.update hp (.inl rfl) v) (.inl rfl) w)
  simp only [cHB, holds_quantifier, holds_implication, holds_membership, holds_falsum]
  simp only [mat, mat2, OpenTuring.Store.set, a0, Nat.one_ne_zero, ite_false, ite_true]
  unfold Covered
  grind

include a0 a1 in
private theorem holds_Sub (t : Nat → V) :
    Holds (fun x y : V => x ∈ y) t (cSubQ a 1 0) ↔ t 1 ⊆ t 0 := by
  classical
  simp only [cSubQ, holds_quantifier, holds_implication, holds_membership]
  simp only [OpenTuring.Store.set, Ne.symm a0, Ne.symm a1, ite_false, ite_true]
  change (∀ x, (x ∉ t 0 → x ∉ t 1)) ↔ ∀ x, x ∈ t 1 → x ∈ t 0
  simp only [not_imp_not]

include a0 a1 matrix in
private theorem holds_HS {t : Nat → V} (hp : Parameters a s t) :
    Holds (fun x y : V => x ∈ y) t (cHS a 1 0) ↔
      ∀ x, R x (t 0) → ¬∀ z, z ⊆ t 0 → Covered R (t a) z := by
  have mat (x : V) := matrix (OpenTuring.Store.set t 1 x) (Parameters.update hp (.inr (.inl rfl)) x)
  have hb (x z : V) := holds_HB a0 matrix
    (Parameters.update (Parameters.update hp (.inr (.inl rfl)) x) (.inr (.inl rfl)) z)
  simp only [cHS, holds_quantifier, holds_implication, holds_falsum, holds_Sub a0 a1]
  simp only [mat, hb, OpenTuring.Store.set, a1, Nat.zero_ne_one, ite_false, ite_true]

include a0 a1 matrix in
private theorem holds_HP {t : Nat → V} (hp : Parameters a s t) :
    Holds (fun x y : V => x ∈ y) t (cHP a 1 0) ↔ OpenTuring.GateModel.HullClosed R (t a) := by
  classical
  have hs (z : V) := holds_HS a0 a1 matrix (Parameters.update hp (.inl rfl) z)
  simp only [cHP, holds_quantifier, holds_implication, holds_membership, hs]
  simp only [OpenTuring.Store.set, a0, ite_false, ite_true]
  unfold OpenTuring.GateModel.HullClosed Covered
  grind

include a0 a1 matrix in
/-- The numeric gate itself supplies a witness hull once its matrix has
been interpreted. The side conditions are exactly `a ≠ 1` and `a ≠ 0`. -/
theorem witness_hull (gate : GateValid (fun x y : V => x ∈ y)) (seed : V) :
    ∃ C, OpenTuring.GateModel.WitnessHull R seed C := by
  classical
  let t := OpenTuring.Store.set s 1 seed
  have hp : Parameters a s t := Parameters.update (fun _ _ _ _ => rfl) (.inr (.inl rfl)) seed
  have hg := gate a 1 0 a1 a0 t
  have core : ¬ Holds (fun x y : V => x ∈ y) t (cCoreQ a 1 0) := by
    intro hc
    apply (holds_falsum (fun x y : V => x ∈ y) t).mp
    apply (holds_implication (fun x y : V => x ∈ y) t _ _).mp hg
    apply (holds_implication (fun x y : V => x ∈ y) t _ _).mpr
    intro _
    apply (holds_implication (fun x y : V => x ∈ y) t _ _).mpr
    intro _
    exact hc
  simp only [cCoreQ, holds_quantifier, holds_implication, holds_falsum] at core
  push Not at core
  obtain ⟨C, hb, hh⟩ := core
  have hpC := Parameters.update hp (.inr (.inr rfl)) C
  refine ⟨C, ?_, ?_⟩
  · have converted := (holds_HB a0 matrix hpC).mp hb
    simpa [Covered, t, OpenTuring.Store.set, Ne.symm a1] using converted
  · have converted := (holds_HP a0 a1 matrix hpC).mp hh.1
    simpa [OpenTuring.Store.set] using converted

end OpenTuring.Calculus.CGB2.Semantics.Gate
