module
public import OpenTuring.Logic.ExpandedSubstitution
public import OpenTuring.SetTheory.Forcing.ClassForcing
public import OpenTuring.SetTheory.ExpandedZFCContext

/-! The named ZFC adapter for the generic forcing translation. -/
@[expose] public section

namespace OpenTuring.SquareRepresentation.SetContextWithChoice

open OpenTuring.Calculus.RelationEquations OpenTuring.Logic.FirstOrder
variable {V : Type v}

namespace OrdinaryContext

variable {E : V → V → Prop} (h : ZFCModel E) (inhabited : Nonempty V)

noncomputable abbrev underlying :=
  (OpenTuring.Logic.FirstOrder.Expanded.zfcExpansion h).contextWithChoice inhabited

theorem formula_from_definition {n : Nat} {predicate : (Nat → V) → Prop}
    (defn : (underlying h inhabited).square.Definable n predicate) :
    ∃ f : Expanded.Formula V, Expanded.Bound f n ∧
      ∀ env, Expanded.eval E (fun _ _ => False) id f env ↔ predicate env := by
  obtain ⟨p, scope, meaning⟩ := defn
  exact ⟨Expanded.ClassRelation.compile p, Expanded.ClassRelation.compile_scope p scope,
    fun env => (Expanded.ClassRelation.compile_eval p env).trans (meaning env)⟩

theorem forcing_language_exists : Nonempty (OpenTuring.SetTheory.Forcing.Language (underlying h inhabited).forcingSemantics) := by
  let N := underlying h inhabited
  obtain ⟨r, rScope, rEval⟩ := formula_from_definition h inhabited
    (N.refines_def (n := 2) (p := 0) (q := 1) (by decide) (by decide))
  obtain ⟨e, eScope, eEval⟩ := formula_from_definition h inhabited
    (N.orderEdge_def (n := 3) (p := 0) (x := 1) (y := 2) (by decide) (by decide) (by decide))
  exact ⟨r, rScope, rEval, e, eScope, eEval⟩

/-- For a fixed ground parameter, coverage defines a class of conditions. -/
theorem covers_ground_definable (x : V) :
    (underlying h inhabited).GroundUnary (fun p => (underlying h inhabited).Covers p x) := by
  obtain ⟨c, scope, meaning⟩ := formula_from_definition h inhabited
    ((underlying h inhabited).covers_def (n := 2) (p := 0) (x := 1) (by decide) (by decide))
  let args := Expanded.binaryArguments (.variable 0) (.named x)
  refine ⟨c.substitute args, Expanded.substitute_bound c scope ?_, fun env =>
    (Expanded.eval_substitute E _ id c args env).trans (meaning _)⟩
  intro i _
  simp only [args, Expanded.binaryArguments]
  split
  · exact Nat.zero_lt_succ _
  · trivial

end OrdinaryContext
end OpenTuring.SquareRepresentation.SetContextWithChoice
