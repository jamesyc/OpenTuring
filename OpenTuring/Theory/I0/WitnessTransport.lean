module
public import OpenTuring.Theory.I0.Witness
public import OpenTuring.FirstOrder.MembershipEquivalence

/-! The six parameters of a proper ultrapower witness are first-order definable. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevelDef cumulativeLevel_defines)

open OpenTuring.SetTheory.Classes (relativeConstructibleDef)
namespace OpenTuring.Theory.I0
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Rank
variable {V M : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Read the six witness fields as parameters to the axiom body.
This is a statement about the model's sets, so it can be used in
internal natural-number recursion. -/
def witnessDataDef : SetTheorySemisentence 6 :=
  “lambda kappa lower X U graph.
    !evenOrdinalDef lambda ∧ !IsOrdinal.dfn kappa ∧ kappa ∈ lambda ∧
    !cumulativeLevelDef lower lambda ∧ (∃ upper, !succ.dfn upper lambda ∧ !cumulativeLevelDef X upper) ∧
    !constructibleUltrafilterDef X U ∧ !realizesUltrapowerDef X U ∧
    !ultrapowerEmbeddingDef X U X X ∧ !ultrapowerEmbeddingDef X U lambda lambda ∧
    ¬!ultrapowerEmbeddingDef X U kappa kappa ∧
    (∀ a ∈ kappa, !ultrapowerEmbeddingDef X U a a) ∧
    !ultrapowerRestrictionDef X U lower lower graph ∧ !relativeConstructibleDef X graph ∧
    !elementaryOnConstructibleStagesDef X U”

theorem witnessData_defines :
    Defined (fun v : Fin 6 → V => Witness (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) witnessDataDef := by
  refine .mk fun v => ?_
  have reading (X U D graph : V) : ultrapowerRestrictionDef.Eval (X :> U :> D :> D :> fun _ : Fin 1 => graph) Empty.elim ↔
      Restricts X U D D graph := by
    simpa only [Matrix.vec_single_eq_const] using restriction_eval X U D D graph
  have exactFields : witnessDataDef.Evalb v ↔
      evenOrdinalDef.Evalb ![v 0] ∧ IsOrdinal (v 1) ∧ v 1 ∈ v 0 ∧ v 2 = cumulativeLevel (v 0) ∧
      v 3 = cumulativeLevel (SetTheory.succ (v 0)) ∧ constructibleUltrafilterDef.Evalb ![v 3, v 4] ∧
      realizesUltrapowerDef.Evalb ![v 3, v 4] ∧ MapAt (v 3) (v 4) (v 3) (v 3) ∧
      MapAt (v 3) (v 4) (v 0) (v 0) ∧ ¬MapAt (v 3) (v 4) (v 1) (v 1) ∧
      (∀ i ∈ v 1, MapAt (v 3) (v 4) i i) ∧ Restricts (v 3) (v 4) (v 2) (v 2) (v 5) ∧
      RelativeConstructible (v 3) (v 5) ∧ elementaryOnConstructibleStagesDef.Evalb ![v 3, v 4] := by
    simp [witnessDataDef, reading, MapAt, IsOrdinal.defined.iff, cumulativeLevel_defines.iff,
      succ.defined.iff, relativeConstructible_defines.iff, Matrix.vec_single_eq_const,
      Matrix.comp_vecCons', Function.comp_def]
  exact exactFields.trans ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩ =>
    ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩, fun w =>
    ⟨w.even, w.criticalOrdinal, w.below, w.lowerLevel, w.carrier, w.ultrafilter, w.collapse,
      w.fixesCarrier, w.fixesHeight, w.movesCritical, w.fixesBelow, w.restriction, w.proper, w.stages⟩⟩

variable [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem Witness.of_membership_equiv (e : V ≃ M) (edges : ∀ a b, a ∈ b ↔ e a ∈ e b) {height κ W X U g : V}
    (w : Witness height κ W X U g) : Witness (e height) (e κ) (e W) (e X) (e U) (e g) := by
  let env : Fin 6 → V := ![height,κ,W,X,U,g]
  have h := (OpenTuring.FirstOrder.MembershipFragment.equiv_realize e edges witnessDataDef env).mp ((witnessData_defines.iff env).mpr w)
  exact (witnessData_defines.iff (e ∘ env)).mp h

end OpenTuring.Theory.I0
