module
public import OpenTuring.Theory.I0.Iteration.Hulls.CanonicalStageInputs

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.FirstOrder.MembershipFragment (toFormula toFormula_eval)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun (a b : V) => a ∈ b)

private def ChartCandidate (C : V) {k : Nat} (φ : Formula (k + 1)) (params : Fin k → V) (stage index : V) : Prop :=
  IsOrdinal stage ∧ IsOrdinal index ∧ ∃ c ∈ C, ∃ y,
    CanonicalStageRead C stage c index y ∧ φ.eval E (Fin.cases y params)

private def chartCandidateDef {k : Nat} (φ : Formula (k + 1)) : SetTheorySemisentence (k + 3) :=
  let body := toFormula φ
  “C stage index. !IsOrdinal.dfn stage ∧ !IsOrdinal.dfn index ∧ ∃ c ∈ C, ∃ y,
    !canonicalStageReadDef C stage c index y ∧ !body y ⋯”

private theorem chartCandidate_eval {k : Nat} (φ : Formula (k + 1)) (C stage index : V) (params : Fin k → V) :
    (chartCandidateDef φ).Evalb (C :> stage :> index :> params) ↔ ChartCandidate C φ params stage index := by
  have assignment (y : V) : (y :> params) = Fin.cases y params := by
    funext i
    cases i using Fin.cases <;> rfl
  simp [chartCandidateDef, ChartCandidate, IsOrdinal.defined.iff, canonicalStageRead_defines.iff,
    ← Semiformula.Evalb.eq_1, toFormula_eval, assignment, Matrix.comp_vecCons', Function.comp_def]

private theorem chartCandidate_definable (C : V) {k : Nat} (φ : Formula (k + 1)) (params : Fin k → V) :
    ℒₛₑₜ-relation[V] (ChartCandidate C φ params) := by
  let slots : Fin (k + 3) → SetTheorySemiterm V 2 := &C :> #0 :> #1 :> fun i => &(params i)
  refine ⟨(Rew.embSubsts slots) ▹ chartCandidateDef φ, fun v => ?_⟩
  rw [Semiformula.eval_embSubsts]
  have values : Semiterm.val v id ∘ slots = C :> v 0 :> v 1 :> params := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
  rw [values]
  exact chartCandidate_eval φ C (v 0) (v 1) params

/-- Read the witness belonging to a supplied carrier parameter at
the lexicographically least ordinal address admitting a witness. -/
def LeastChartWitness (C c : V) {k : Nat} (φ : Formula (k + 1)) (params : Fin k → V) (y : V) : Prop :=
  ∃ a i, ChartCandidate C φ params a i ∧ CanonicalStageRead C a c i y ∧ φ.eval E (Fin.cases y params) ∧
    (∀ earlier ∈ a, ∀ j, ¬ ChartCandidate C φ params earlier j) ∧ ∀ earlier ∈ i, ¬ ChartCandidate C φ params a earlier

def leastChartWitnessDef {k : Nat} (φ : Formula (k + 1)) : SetTheorySemisentence (k + 3) :=
  let body := toFormula φ
  let candidate := chartCandidateDef φ
  “y C c. ∃ a i, !candidate C a i ⋯ ∧ !canonicalStageReadDef C a c i y ∧ !body y ⋯ ∧
    (∀ earlier ∈ a, ∀ j, ¬!candidate C earlier j ⋯) ∧ ∀ earlier ∈ i, ¬!candidate C a earlier ⋯”

theorem LeastChartWitness.satisfies {C c y : V} {k : Nat} {φ : Formula (k + 1)} {params : Fin k → V}
    (chosen : LeastChartWitness C c φ params y) : φ.eval E (Fin.cases y params) := by
  obtain ⟨_, _, _, _, truth, _, _⟩ := chosen
  exact truth

theorem leastChartWitness_eval {k : Nat} (φ : Formula (k + 1)) (C c y : V) (params : Fin k → V) :
    (leastChartWitnessDef φ).Evalb (y :> C :> c :> params) ↔ LeastChartWitness C c φ params y := by
  have assignment : (y :> params) = Fin.cases y params := by funext j; cases j using Fin.cases <;> rfl
  simp [leastChartWitnessDef, LeastChartWitness, chartCandidate_eval, canonicalStageRead_defines.iff,
    ← Semiformula.Evalb.eq_1, toFormula_eval, assignment, Matrix.comp_vecCons', Function.comp_def]

/-- When a formula has a witness, some carrier parameter yields a
unique witness through its least ordinal address. -/
theorem Witness.least_chart_witness_exists {height κ W X U graph : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    {k : Nat} (φ : Formula (k + 1)) (params : Fin k → ConstructiblePoint X)
    (available : ∃ y : ConstructiblePoint X, φ.eval ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) (Fin.cases y params)) :
    letI := class_zf X
    ∃ c ∈ basePoint X, ∃! y, LeastChartWitness (basePoint X) c φ params y := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  obtain ⟨y, holds⟩ := available
  obtain ⟨a, i, aOrd, iOrd, c, hc, read, _⟩ := w.constructible_elements_defined_by_ordinals closed y
  let P (a : Point) := ∃ i, ChartCandidate C φ params a i
  have pDef : ℒₛₑₜ-predicate[Point] P :=
    Definable.exs (R := fun env i => ChartCandidate C φ params (env 0) i)
      ((chartCandidate_definable C φ params).retraction ![1,0])
  obtain ⟨stage, hit, leastStage⟩ := exists_minimal P pDef ⟨aOrd.toOrdinal, i, aOrd, iOrd, c, hc, y, read, holds⟩
  let Q (i : Point) := ChartCandidate C φ params stage.val i
  have qDef : ℒₛₑₜ-predicate[Point] Q := by
    have cand := chartCandidate_definable C φ params
    unfold Q
    definability
  obtain ⟨j, found⟩ := hit
  obtain ⟨index, selected, leastIndex⟩ := exists_minimal Q qDef ⟨found.2.1.toOrdinal, found⟩
  have selectedEntry := selected
  obtain ⟨_, _, carrier, inC, witness, describes, truth⟩ := selectedEntry
  have noEarlierStage : ∀ a ∈ stage.val, ∀ j, ¬ChartCandidate C φ params a j := by
    intro a ha j candidate
    exact not_lt_of_ge (leastStage candidate.1.toOrdinal ⟨j,candidate⟩) ha
  have noEarlierIndex : ∀ i ∈ index.val, ¬ChartCandidate C φ params stage.val i := by
    intro i hi candidate
    exact not_lt_of_ge (leastIndex candidate.2.1.toOrdinal candidate) hi
  refine ⟨carrier, inC, witness, ⟨stage.val,index.val,selected,describes,truth,noEarlierStage,noEarlierIndex⟩, ?_⟩
  intro other otherDescription
  obtain ⟨b, j, candidate, read, _, stageLeast, indexLeast⟩ := otherDescription
  have sameStage : b = stage.val := by
    rcases lt_trichotomy candidate.1.toOrdinal stage with before | same | after
    · exact (noEarlierStage b before j candidate).elim
    · exact congrArg Ordinal.val same
    · exact (stageLeast stage.val after index.val selected).elim
  subst b
  have sameIndex : j = index.val := by
    rcases lt_trichotomy candidate.2.1.toOrdinal index with before | same | after
    · exact (noEarlierIndex j before candidate).elim
    · exact congrArg Ordinal.val same
    · exact (indexLeast index.val after selected).elim
  subst j
  exact w.canonical_stage_read_unique closed stage.ordinal read describes

end OpenTuring.Theory.I0.Iteration
