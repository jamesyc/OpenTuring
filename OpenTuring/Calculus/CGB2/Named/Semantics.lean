module
public import OpenTuring.Calculus.CGB2.Named.Compilation
public import OpenTuring.Calculus.CGB2.Semantics.Freshness
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Named.Semantics
open OpenTuring.ClassicalProof.Named
open OpenTuring.Calculus.CGB2.Primitive
open OpenTuring.Calculus.CGB2.Semantics

/-- Ordinary equality and membership semantics of the library's named syntax. -/
def eval {V : Type u} (mem : V → V → Prop) : FOFormula → (Nat → V) → Prop
  | .bot, _ => False
  | .eq x y, s => s x = s y
  | .mem x y, s => mem (s x) (s y)
  | .imp p q, s => eval mem p s → eval mem q s
  | .all x p, s => ∀ v, eval mem p (OpenTuring.Store.set s x v)

variable {V : Type u} (mem : V → V → Prop)

@[simp] theorem eval_not (p : FOFormula) (s : Nat → V) :
    eval mem p.not s ↔ ¬eval mem p s := Iff.rfl

@[simp] theorem eval_and (p q : FOFormula) (s : Nat → V) :
    eval mem (.and p q) s ↔ eval mem p s ∧ eval mem q s := by
  classical
  change ¬(_ → ¬_) ↔ _ ∧ _
  simp

@[simp] theorem eval_iff (p q : FOFormula) (s : Nat → V) :
    eval mem (.iff p q) s ↔ (eval mem p s ↔ eval mem q s) := by
  rw [eval_and]
  exact iff_iff_implies_and_implies.symm

@[simp] theorem eval_ex (x : Nat) (p : FOFormula) (s : Nat → V) :
    eval mem (.ex x p) s ↔ ∃ v, eval mem p (OpenTuring.Store.set s x v) := by
  classical
  change (¬∀ v, ¬_) ↔ _
  simp

theorem eval_fresh (p : FOFormula) {x : Nat} (fresh : p.usesVar x = false)
    (s : Nat → V) (v : V) : eval mem p (OpenTuring.Store.set s x v) ↔ eval mem p s := by
  induction p generalizing s with
  | bot => rfl
  | eq y z | mem y z =>
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at fresh
    simp only [eval, OpenTuring.Store.set, Ne.symm fresh.1, Ne.symm fresh.2, ite_false]
  | imp p q hp hq =>
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff] at fresh
    exact imp_congr (hp fresh.1 s) (hq fresh.2 s)
  | all y p hp =>
    simp only [FOFormula.usesVar, Bool.or_eq_false_iff, natEq_eq_false] at fresh
    apply forall_congr'
    intro w
    rw [update_comm s fresh.1]
    exact hp fresh.2 _

theorem eval_subst (p : FOFormula) {x y : Nat} (hx : p.hasBound x = false)
    (hy : p.hasBound y = false) (s : Nat → V) :
    eval mem (p.subst x y) s ↔ eval mem p (OpenTuring.Store.set s x (s y)) := by
  induction p generalizing s with
  | bot => rfl
  | eq a b | mem a b =>
    simp only [FOFormula.subst, eval, OpenTuring.Store.set]
    by_cases ha : a = x <;> by_cases hb : b = x <;> simp [ha, hb]
  | imp p q hp hq =>
    simp only [FOFormula.hasBound, Bool.or_eq_false_iff] at hx hy
    exact imp_congr (hp hx.1 hy.1 s) (hq hx.2 hy.2 s)
  | all z p hp =>
    simp only [FOFormula.hasBound, Bool.or_eq_false_iff, natEq_eq_false] at hx hy
    simp only [FOFormula.subst, Ne.symm hx.1, ite_false, eval]
    apply forall_congr'
    intro v
    rw [hp hx.2 hy.2, show OpenTuring.Store.set s z v y = s y by simp [OpenTuring.Store.set, hy.1],
      update_comm s (Ne.symm hx.1)]

/-- Soundness uses the library's actual eigenvariable and substitution
side conditions. No completeness or set-theoretic axiom is assumed. -/
theorem sound {Ax : FOFormula → Prop}
    (axioms : ∀ p, Ax p → ∀ s : Nat → V, eval mem p s)
    {Γ : List FOFormula} {p : FOFormula} (proof : ND Ax Γ p)
    (s : Nat → V) (context : ∀ q ∈ Γ, eval mem q s) : eval mem p s := by
  induction proof generalizing s with
  | ax h => exact axioms _ h s
  | hyp h => exact context _ h
  | weaken sub _ ih => exact ih s fun q h => context q (sub q h)
  | impI _ ih =>
    intro h
    apply ih s
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h
    · exact context q hq
  | impE _ _ ih₁ ih₂ => exact ih₁ s context (ih₂ s context)
  | efq => exact False.elim
  | dne => exact Classical.byContradiction
  | @allI Γ x p fresh _ ih =>
    intro v
    exact ih _ fun q hq => (eval_fresh mem q (fresh q hq) s v).mpr (context q hq)
  | allE hx hy _ ih => exact (eval_subst mem _ hx hy s).mpr (ih s context (s _))
  | allDist => exact fun h hp v => h v (hp v)
  | eqRefl => rfl
  | eqTrans => exact fun h₁ h₂ => h₁.symm.trans h₂
  | eqMemL x y z =>
    change s x = s y → mem (s x) (s z) → mem (s y) (s z)
    exact fun h m => h ▸ m
  | eqMemR x y z =>
    change s x = s y → mem (s z) (s x) → mem (s z) (s y)
    exact fun h m => h ▸ m

/-- The optional compiler's native-label renaming has its exact ordinary
meaning, for all primitive formulas including native inequality. -/
theorem eval_named (p : Formula) (s : Nat → V) :
    eval mem (OpenTuring.Calculus.CGB2.Named.named p) s ↔ p.eval mem (fun x y => x ≠ y) (s ∘ OpenTuring.ClassicalProof.CGB2Iso.sw) := by
  induction p generalizing s with
  | F | E | N => rfl
  | I p q hp hq => exact imp_congr (hp s) (hq s)
  | Q x p hp =>
    apply forall_congr'
    intro v
    rw [hp]
    have env : OpenTuring.Store.set s (OpenTuring.ClassicalProof.CGB2Iso.sw x) v ∘ OpenTuring.ClassicalProof.CGB2Iso.sw = OpenTuring.Store.set (s ∘ OpenTuring.ClassicalProof.CGB2Iso.sw) x v := by
      funext i
      have equal : OpenTuring.ClassicalProof.CGB2Iso.sw i = OpenTuring.ClassicalProof.CGB2Iso.sw x ↔ i = x := ⟨OpenTuring.ClassicalProof.CGB2Iso.sw_inj, congrArg OpenTuring.ClassicalProof.CGB2Iso.sw⟩
      simp only [Function.comp_apply, OpenTuring.Store.set, equal]
    rw [env]

theorem eval_equalityDefinition (x y : Nat) (s : Nat → V) :
    eval mem (OpenTuring.Calculus.CGB2.Named.equalityDefinition x y) s ↔
      (s x = s y ↔ ∀ z, (mem z (s x) ↔ mem z (s y)) ∧ (mem (s x) z ↔ mem (s y) z)) := by
  rw [OpenTuring.Calculus.CGB2.Named.equalityDefinition, eval_iff]
  apply iff_congr Iff.rfl
  apply forall_congr'
  intro z
  rw [eval_and, eval_iff, eval_iff]
  have hx : x ≠ max x y + 1 := by omega
  have hy : y ≠ max x y + 1 := by omega
  simp only [eval, OpenTuring.Store.set, hx, hy, ite_false, ite_true]

end OpenTuring.Calculus.CGB2.Named.Semantics
