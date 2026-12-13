module
public import OpenTuring.SetTheory.Membership.Context
public import OpenTuring.Logic.Membership.ScopedFormula

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.SetTheory.Membership

open OpenTuring.Logic.FirstOrder

variable {V : Type u} {E r : V → V → Prop}

/-- Free slots 0 and 1 are the two arguments. The remaining live slots
name the finitely many parameters of the membership formula. -/
def PureBinary (E r : V → V → Prop) : Prop :=
  ∃ (params : List V) (p : Formula), Bound p (params.length + 2) ∧
    ∀ s : Nat → V, (∀ i (hi : i < params.length), s (2 + i) = params[i]) →
      (eval E p s ↔ r (s 0) (s 1))

theorem PureBinary.of_formula (p : Formula) (bound : Bound p 2)
    (meaning : ∀ s, eval E p s ↔ r (s 0) (s 1)) : PureBinary E r :=
  ⟨[], p, bound, fun s _ => meaning s⟩

/-- A scoped formula with a parameter assignment defines a pure binary relation. -/
theorem PureBinary.of_scoped {n : Nat} (p : ScopedFormula (n+2)) (env : Nat → V)
    (meaning : ∀ x y, eval E p.formula (pushValue (pushValue env y) x) ↔ r x y) :
    PureBinary E r := by
  let params := List.ofFn (fun i : Fin n => env i)
  refine ⟨params, p.formula, ?_, ?_⟩
  · simpa [params] using p.bound
  · intro s agrees
    have same (i : Fin (n+2)) :
        s i = pushValue (pushValue env (s 1)) (s 0) i := by
      obtain ⟨i, hi⟩ := i
      rcases i with _ | ⟨_ | i⟩
      · rfl
      · rfl
      · have h := agrees i (by simp only [params, List.length_ofFn]; omega)
        change s (i+2) = env i
        simpa [params, Nat.add_comm 2 i] using h
    exact (p.eval_iff_eval E (fun i => s i) s (fun _ => rfl)).symm.trans
      ((p.eval_iff_eval E _ _ same).trans (meaning (s 0) (s 1)))

/-- Recover a scoped formula and parameter assignment when a default point exists. -/
theorem PureBinary.to_scoped (defined : PureBinary E r) (default : V) :
    ∃ (n : Nat) (p : ScopedFormula (n+2)) (env : Nat → V),
      ∀ x y, eval E p.formula (pushValue (pushValue env y) x) ↔ r x y := by
  obtain ⟨params, p, bound, meaning⟩ := defined
  refine ⟨params.length, ⟨p, bound⟩, (fun i => params[i]?.getD default), ?_⟩
  intro x y
  apply meaning
  intro i hi
  rw [Nat.add_comm]
  change params[i]?.getD default = params[i]
  simp [List.getElem?_eq_getElem hi]


private def keepArguments : Nat → Nat
  | 0 => 0
  | 1 => 1
  | i+2 => i+3

/-- Restrict a pure definable relation to an internal domain. The domain is
one additional parameter; no new relation symbols or schema instances are used. -/
theorem PureBinary.restrictDomain {P : V → V → Prop} (defined : PureBinary E P) (domain : V) :
    PureBinary E (fun x y => E x domain ∧ P x y) := by
  obtain ⟨n, p, env, meaning⟩ := defined.to_scoped domain
  let lifted : ScopedFormula (n+3) := ⟨rename keepArguments p.formula,
    rename_bounded p.formula p.bound keepArguments (by
      intro i hi
      rcases i with _ | ⟨_ | i⟩
      · simp [keepArguments]
      · simp [keepArguments]
      · change i+3 < n+3
        omega)⟩
  let body := ScopedFormula.both (ScopedFormula.memAt (0 : Fin (n+3)) 2) lifted
  refine PureBinary.of_scoped body (pushValue env domain) ?_
  intro x y
  change (E x domain ∧ eval E lifted.formula
    (pushValue (pushValue (pushValue env domain) y) x)) ↔ _
  apply and_congr_right
  intro _
  have assignment : pushValue (pushValue (pushValue env domain) y) x ∘ keepArguments =
      pushValue (pushValue env y) x := by
    funext i
    rcases i with _ | ⟨_ | i⟩ <;> rfl
  change eval E (rename keepArguments p.formula) _ ↔ P x y
  rw [eval_rename, assignment]
  exact meaning x y

end OpenTuring.SetTheory.Membership
