module
public import OpenTuring.Calculus.RelationEquations.Guarded.TermAlgebra
public import OpenTuring.Calculus.RelationEquations.Guarded.Signature
@[expose] public section

open OpenTuring.Rewriting

namespace OpenTuring.Equational

open OpenTuring.Calculus.RelationEquations.Guarded.Templates

/-- Ground derivability for the ten equations of the guarded calculus. -/
abbrev Derives := OpenTuring.Calculus.RelationEquations.Guarded.DerivesFrom equations

theorem Derives.sound {A : Type} {M : NativeAlgebra A} (model : M.Models) {s t : RawTerm}
    (h : Derives s t) : M.evalRaw s = M.evalRaw t := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i₁ i₂ => exact i₁.trans i₂
  | instanceOf listed _ safe => exact model.ground listed _ safe
  | context ctx _ ih =>
    induction ctx with
    | hole => exact ih
    | app tag before nested after ihCtx =>
      simp only [RawContext.fill, NativeAlgebra.evalRaw, RawTerm.fold_app, List.map_append,
        List.map_cons, NativeAlgebra.evalRaw] at ihCtx ⊢
      rw [ihCtx]

namespace Derives

def congruence : TermCongruence where
  r := Derives
  iseqv := ⟨GuardedPattern.DerivesUnder.refl, GuardedPattern.DerivesUnder.symm,
    GuardedPattern.DerivesUnder.trans⟩
  context := GuardedPattern.DerivesUnder.context

theorem models_termAlgebra : congruence.termAlgebra.Models := by
  apply NativeAlgebra.models_of_raw
  intro eq listed a b c d safe
  induction a using Quotient.inductionOn with | _ a =>
  induction b using Quotient.inductionOn with | _ b =>
  induction c using Quotient.inductionOn with | _ c =>
  let values := NativeAlgebra.valuation a b c d
  have safe' : Guarded (values 3) := safe
  have valuation_eval : congruence.termAlgebra.evalRaw ∘ values =
      NativeAlgebra.valuation (congruence.classOf a) (congruence.classOf b) (congruence.classOf c) (congruence.termAlgebra.evalRaw d) := by
    funext i
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> simp [values, NativeAlgebra.valuation,
      congruence.evalRaw_termAlgebra] <;> rfl
  have inst : congruence.termAlgebra.evalRaw (eq.1.instantiate values) =
      congruence.termAlgebra.evalRaw (eq.2.instantiate values) := by
    simpa only [congruence.evalRaw_termAlgebra] using congruence.class_eq_iff.mpr (GuardedPattern.DerivesUnder.instanceOf listed values safe')
  simpa only [NativeAlgebra.eval_instantiate, valuation_eval, TermCongruence.classOf] using inst


end Derives

/-- Equational completeness for the guarded syntax, before any interpretation
as membership relations. -/
theorem guarded_derives_iff (s t : RawTerm) :
    Derives s t ↔ ∀ (A : Type) (M : NativeAlgebra A), M.Models → M.evalRaw s = M.evalRaw t := by
  refine ⟨fun h _ _ model => h.sound model, fun h => Derives.congruence.class_eq_iff.mp ?_⟩
  simpa only [Derives.congruence.evalRaw_termAlgebra] using
    h _ Derives.congruence.termAlgebra Derives.models_termAlgebra

end OpenTuring.Equational
