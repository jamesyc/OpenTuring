module
public import OpenTuring.SetTheory.Supported.StageActionFamilies
public import OpenTuring.SetTheory.Supported.RawActionOperations
public import OpenTuring.SetTheory.Supported.DerivativeOperations

/-! The lower actions of a new stage are constructed from the earlier
represented stage actions and actual derivative graphs. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

def lowerActionDef : SetTheorySemisentence 6 :=
  f“out pool actions height graph beta.
    (!Pool.zeroDef beta ∧ !atomDerivativeDef out pool height graph) ∨
    (¬!Pool.zeroDef beta ∧ out = !value.dfn (!value.dfn actions beta) (!derivativeDef pool beta height graph))”

def lowerFamilyDef : SetTheorySemisentence 5 :=
  f“out pool actions height graph. ∀ p, p ∈ out ↔ ∃ beta ∈ height, ∃ image,
    !lowerActionDef image pool actions height graph beta ∧ p = !kpair.dfn beta image”

def lowerFamiliesDef : SetTheorySemisentence 5 :=
  f“out pool books actions height. ∃ autos, !automorphismsDef autos pool books height ∧
    ∀ p, p ∈ out ↔ ∃ graph ∈ autos, ∃ maps,
      !lowerFamilyDef maps pool actions height graph ∧ p = !kpair.dfn graph maps”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def lowerAction (pool actions height graph beta : V) : V := by
  classical
  exact if beta = 0 then atomDerivative pool height graph
    else value (value actions beta) (derivative pool beta height graph)

theorem lowerAction_defines :
    ℒₛₑₜ-function₅[V] (lowerAction : V → V → V → V → V → V) via lowerActionDef :=
  .mk fun v => by
    classical
    by_cases raw : v 5 = 0 <;>
      simp [lowerActionDef, Pool.zeroDef_defines.iff, atomDerivative_defines.iff,
        derivative_defines.iff, value.defined.iff, lowerAction, raw]

theorem lowerAction_defined (pool actions height : V) :
    ℒₛₑₜ-function₂[V] (lowerAction pool actions height) := by
  apply Language.Definable.substitution (f := ![fun v : Fin 3 → V => v 0, fun _ => pool,
    fun _ => actions, fun _ => height, fun v => v 1, fun v => v 2]) lowerAction_defines.to_definable
  simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  exact ⟨Language.DefinableFunction.projection _, Language.DefinableFunction.const _,
    Language.DefinableFunction.const _, Language.DefinableFunction.const _,
    Language.DefinableFunction.projection _, Language.DefinableFunction.projection _, fun i => Fin.elim0 i⟩

noncomputable def lowerFamily (pool actions height graph : V) : V :=
  parameterGraph (lowerAction pool actions height) (lowerAction_defined pool actions height) height graph

theorem lowerFamily_defines :
    ℒₛₑₜ-function₄[V] (lowerFamily : V → V → V → V → V) via lowerFamilyDef :=
  .mk fun v => by
    change lowerFamilyDef.Evalb v ↔ v 0 = lowerFamily (v 1) (v 2) (v 3) (v 4)
    rw [mem_ext_iff]
    simp [lowerFamilyDef, lowerAction_defines.iff, kpair.defined.iff, lowerFamily, mem_parameterGraph,
      Semiformula.eval_nestFormulae, Matrix.vecForall_iff, Matrix.empty_eq, Fin.forall_fin_succ]
    constructor
    · intro spec point
      exact (spec point).trans ⟨by
        rintro ⟨beta, betaIn, image, reads, shape⟩
        exact ⟨beta, betaIn, (reads _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) ▸ shape⟩, by
        rintro ⟨beta, betaIn, shape⟩
        refine ⟨beta, betaIn, lowerAction (v 1) (v 2) (v 3) (v 4) beta, ?_, shape⟩
        rintro _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
        rfl⟩
    · intro spec point
      exact (spec point).trans ⟨by
        rintro ⟨beta, betaIn, shape⟩
        refine ⟨beta, betaIn, lowerAction (v 1) (v 2) (v 3) (v 4) beta, ?_, shape⟩
        rintro _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
        rfl, by
        rintro ⟨beta, betaIn, image, reads, shape⟩
        exact ⟨beta, betaIn, (reads _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl) ▸ shape⟩⟩

theorem lowerFamily_defined (pool actions height : V) : ℒₛₑₜ-function₁[V] (lowerFamily pool actions height) :=
  Language.DefinableFunction₄.comp (F := lowerFamily) (hF := lowerFamily_defines.to_definable)
    (Language.DefinableFunction.const pool) (Language.DefinableFunction.const actions)
    (Language.DefinableFunction.const height) (Language.DefinableFunction.projection 0)

noncomputable def lowerFamilies (pool books actions height : V) : V :=
  functionGraphOver (automorphisms pool books height) (lowerFamily pool actions height)
    (lowerFamily_defined pool actions height)

theorem lowerFamilies_defines :
    ℒₛₑₜ-function₄[V] (lowerFamilies : V → V → V → V → V) via lowerFamiliesDef :=
  .mk fun v => by
    change lowerFamiliesDef.Evalb v ↔ v 0 = lowerFamilies (v 1) (v 2) (v 3) (v 4)
    rw [mem_ext_iff]
    simp [lowerFamiliesDef, automorphisms_defines.iff, lowerFamily_defines.iff,
      kpair.defined.iff, lowerFamilies, mem_functionGraphOver,
      Semiformula.eval_nestFormulae, Matrix.vecForall_iff, Matrix.empty_eq, Fin.forall_fin_succ]
    constructor
    · rintro ⟨autos, reads, spec⟩
      have same : autos = automorphisms (v 1) (v 2) (v 4) := reads _ _ _ _ rfl rfl rfl rfl
      subst autos
      intro point
      exact (spec point).trans ⟨by
        rintro ⟨graph, graphIn, maps, reads, shape⟩
        exact ⟨graph, graphIn, (reads _ _ _ _ _ rfl rfl rfl rfl rfl) ▸ shape⟩, by
        rintro ⟨graph, graphIn, shape⟩
        refine ⟨graph, graphIn, lowerFamily (v 1) (v 3) (v 4) graph, ?_, shape⟩
        rintro _ _ _ _ _ rfl rfl rfl rfl rfl
        rfl⟩
    · intro spec
      refine ⟨automorphisms (v 1) (v 2) (v 4), ?_, ?_⟩
      · rintro _ _ _ _ rfl rfl rfl rfl
        rfl
      intro point
      exact (spec point).trans ⟨by
        rintro ⟨graph, graphIn, shape⟩
        refine ⟨graph, graphIn, lowerFamily (v 1) (v 3) (v 4) graph, ?_, shape⟩
        rintro _ _ _ _ _ rfl rfl rfl rfl rfl
        rfl, by
        rintro ⟨graph, graphIn, maps, reads, shape⟩
        exact ⟨graph, graphIn, (reads _ _ _ _ _ rfl rfl rfl rfl rfl) ▸ shape⟩⟩

theorem lowerFamilies_lookup {pool books actions height graph beta : V}
    (graphIn : graph ∈ automorphisms pool books height) (betaIn : beta ∈ height) :
    value (value (lowerFamilies pool books actions height) graph) beta = lowerAction pool actions height graph beta := by
  unfold lowerFamilies
  rw [functionGraphOver_value _ _ _ graphIn]
  unfold lowerFamily
  exact parameterGraph_value _ _ _ _ betaIn

theorem lowerAction_zero (pool actions height graph : V) :
    lowerAction pool actions height graph 0 = atomDerivative pool height graph := by simp [lowerAction]

theorem lowerAction_proper {pool actions height graph beta : V} (proper : beta ≠ 0) :
    lowerAction pool actions height graph beta = value (value actions beta) (derivative pool beta height graph) := by
  simp [lowerAction, proper]

theorem lowerFamilies_laws {order : DefinableGlobalWellOrder V} {pool types books actions height : V}
    (closed : ClosedPool order pool) (heightIn : height ∈ pool) (ordinal : IsOrdinal height)
    (earlier : ∀ beta ∈ height, beta ≠ 0 →
      StageActionLaws pool books beta (typeAt pool types beta) (value actions beta)) :
    LowerActionLaws pool types books height (lowerFamilies pool books actions height) := by
  have group := automorphism_family closed heightIn books
  have heightProper {beta : V} (betaIn : beta ∈ height) : height ≠ 0 := by
    intro zero
    exact not_mem_empty (by simpa only [zero, zero_def] using betaIn)
  refine ⟨?_, ?_, ?_⟩
  · intro graph graphIn beta betaIn
    have auto := (mem_automorphisms ..).mp graphIn
    rw [lowerFamilies_lookup graphIn betaIn]
    by_cases raw : beta = 0
    · rw [raw, lowerAction_zero, typeAt_zero]
      exact auto.atomDerivative closed heightIn ordinal (heightProper betaIn)
    · rw [lowerAction_proper raw]
      exact (earlier beta betaIn raw).permutations _
        ((mem_automorphisms ..).mpr (auto.derivative closed heightIn ordinal betaIn))
  · intro beta betaIn
    rw [lowerFamilies_lookup group.identity_mem betaIn]
    by_cases raw : beta = 0
    · rw [raw, lowerAction_zero, typeAt_zero]
      exact atomDerivative_identity closed heightIn ordinal (heightProper betaIn)
    · rw [lowerAction_proper raw, derivative_identity closed heightIn ordinal betaIn]
      exact (earlier beta betaIn raw).identity
  · intro first firstIn second secondIn beta betaIn
    have one := (mem_automorphisms ..).mp firstIn
    have two := (mem_automorphisms ..).mp secondIn
    rw [lowerFamilies_lookup (group.compose_mem first firstIn second secondIn) betaIn,
      lowerFamilies_lookup firstIn betaIn, lowerFamilies_lookup secondIn betaIn]
    by_cases raw : beta = 0
    · rw [raw, lowerAction_zero, lowerAction_zero, lowerAction_zero]
      exact atomDerivative_compose one two closed heightIn ordinal (heightProper betaIn)
    · rw [lowerAction_proper raw, lowerAction_proper raw, lowerAction_proper raw,
        derivative_compose one two closed heightIn ordinal betaIn]
      exact (earlier beta betaIn raw).compose _
        ((mem_automorphisms ..).mpr (one.derivative closed heightIn ordinal betaIn)) _
        ((mem_automorphisms ..).mpr (two.derivative closed heightIn ordinal betaIn))

end OpenTuring.SetTheory.Supported
