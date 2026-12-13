module
public import Foundation.FirstOrder.SetTheory.ZF.ZF

@[expose] public section
namespace OpenTuring.SetTheory
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [Nonempty V]

/-- Express the two Foundation schemata using their definable predicates
and relations. The same bridge applies to both inner classes. -/
theorem models_zf_of_schemas (basic : V↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧)
    (separate : ∀ (A : V) (P : V → Prop), (ℒₛₑₜ-predicate[V] P) →
      ∃ B : V, ∀ z, z ∈ B ↔ z ∈ A ∧ P z)
    (replace : ∀ (A : V) (R : V → V → Prop), (ℒₛₑₜ-relation[V] R) →
      (∀ x, ∃! y, R x y) → ∃ B : V, ∀ z, z ∈ B ↔ ∃ x ∈ A, R x z) : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  constructor
  rintro σ ((base | sep) | repl)
  · exact basic.models_set base
  · cases sep with
    | separation φ =>
      simp [models_iff, Axiom.separationSchema, Semiformula.eval_univCl, Matrix.comp_vecCons', Function.comp_def,
        -Subtype.forall, -Subtype.exists]
      intro s x
      apply separate x (fun z => φ.Eval (fun _ => z) s)
      refine ⟨(Rew.rewriteMap s) ▹ φ, fun v => ?_⟩
      rw [Semiformula.eval_rewriteMap, Matrix.fun_eq_vec_one v]
      simp [Matrix.vec_single_eq_const]
  · cases repl with
    | replacement φ =>
      simp [models_iff, Axiom.replacementSchema, Semiformula.eval_univCl, Matrix.comp_vecCons', Function.comp_def,
        -Subtype.forall, -Subtype.exists]
      intro s total X
      refine replace X (fun x y => φ.Eval (x :> fun _ : Fin 1 => y) s) ?_ total
      refine ⟨(Rew.rewriteMap s) ▹ φ, fun v => ?_⟩
      rw [Semiformula.eval_rewriteMap, Matrix.fun_eq_vec_two v]
      simp [Matrix.vec_single_eq_const]

end OpenTuring.SetTheory
