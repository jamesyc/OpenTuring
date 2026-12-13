module
public import OpenTuring.SetTheory.Axioms
public import OpenTuring.SetTheory.Axioms.Semantics
public import OpenTuring.SetTheory.Square.SquareChoice
public import OpenTuring.Logic.SetSemantics
public import OpenTuring.Logic.Membership.Renaming

open OpenTuring.SetTheory.Axioms

open OpenTuring.Logic.Membership
@[expose] public section

universe u v

namespace OpenTuring.SquareRepresentation

open OpenTuring.Calculus.RelationEquations

open OpenTuring.Logic.FirstOrder Manifest

variable {A : Type u} {Point : Type v} {M : Algebra A} {S : SquareRepresentation M Point}

private theorem parameter_assignment (s : Nat → Point) (n : Nat) (x y : Point) :
    ∀ i, i < n + 2 →
      parameterEnv (List.ofFn fun i : Fin n => s i) x y i = pushValue (pushValue s y) x i := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      have inside : i < n := by omega
      change ((List.ofFn fun i : Fin n => s i)[i]?).getD x = s i
      rw [List.getElem?_eq_getElem (by simpa using inside), List.getElem_ofFn]
      rfl

theorem separation_schema (P : QuasiProjections S) (hM : M.Models preceding)
    (names : ∀ x, S.Named x) (p : Formula) (n : Nat) (bound : Bound p (n + 1)) (env : Nat → Point) :
    eval (S.rel (M.constant .E)) (separationSchema n p) env := by
  apply eval_allPrefix
  intro environment
  apply (OpenTuring.SetTheory.Axioms.eval_separation p environment).mpr
  intro input
  let σ : Nat → Nat := fun i => if i = 0 then 0 else i + 1
  let E := S.rel (M.constant .E)
  let params := List.ofFn fun i : Fin n => environment i
  let formula := RelationFormula.liftMembership (M.constant .E) (rename σ p)
  have renameBound : Bound (rename σ p) (n + 2) := rename_bounded p bound σ fun i hi => by
    unfold σ
    split <;> omega
  have formulaBound : formula.Bound (params.length + 2) := by
    simpa only [formula, params, List.length_ofFn, RelationFormula.liftMembership_bound] using renameBound
  obtain ⟨output, result⟩ := S.separation P hM names params formula formulaBound input input
  refine ⟨output, fun x => (result x).trans (and_congr_right fun _ => ?_)⟩
  rw [RelationFormula.liftMembership_eval]
  have param := parameter_assignment environment n x input
  have h₁ := eval_congr_bound (E := E) (rename σ p) renameBound param
  have h₂ := OpenTuring.Logic.Membership.eval_rename E p σ (pushValue (pushValue environment input) x)
  have compose : pushValue (pushValue environment input) x ∘ σ = pushValue environment x := by
    funext i
    cases i <;> rfl
  rw [compose] at h₂
  exact h₁.trans h₂

theorem replacement_schema (P : QuasiProjections S) (hM : M.Models preceding)
    (names : ∀ x, S.Named x) (p : Formula) (n : Nat) (bound : Bound p (n + 2)) (env : Nat → Point) :
    eval (S.rel (M.constant .E)) (replacementSchema n p) env := by
  apply eval_allPrefix
  intro environment
  apply (OpenTuring.SetTheory.Axioms.eval_replacement p environment).mpr
  dsimp only
  intro unique input
  let params := List.ofFn fun i : Fin n => environment i
  let formula := RelationFormula.liftMembership (M.constant .E) p
  have formulaBound : formula.Bound (params.length + 2) := by
    simpa only [formula, params, List.length_ofFn, RelationFormula.liftMembership_bound] using bound
  have description (x y : Point) :
      RelationFormula.eval S formula (parameterEnv params x y) ↔
        eval (S.rel (M.constant .E)) p (pushValue (pushValue environment y) x) := by
    rw [RelationFormula.liftMembership_eval]
    exact eval_congr_bound p bound (parameter_assignment environment n x y)
  obtain ⟨output, result⟩ := definable_image P hM names params formula formulaBound
    (fun x y z hy hz => unique x y z ((description x y).mp hy) ((description x z).mp hz)) input
  exact ⟨output, fun y => (result y).trans (exists_congr fun x => and_congr_right fun _ => description x y)⟩

end OpenTuring.SquareRepresentation
