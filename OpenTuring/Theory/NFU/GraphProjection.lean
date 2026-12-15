module
public import OpenTuring.Theory.NFU.RankInitiality

/-! Existential projection on the fixed graph-type class. The projection set
is built by an actual stratified formula. Its two copies of each definitional
parameter occupy independent type lanes, while retaining the same value. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E R : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

def GraphAvoid (R : V → V → Prop) (parameter bound : V) : Prop :=
  model.IsGraphType bound ∧ ∀y, model.IsGraphType y → model.GraphRankLe y bound → ¬R y parameter

theorem graphAvoid_defined
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1))) :
    Definable E (fun _ : Fin 2 => 0) (fun args => model.GraphAvoid R (args 0) (args 1)) := by
  have witnessType : Definable E (fun _ : Fin 3 => 0)
      (fun args => model.IsGraphType (args 0)) := model.isGraphType_defined _ 0
  have smaller : Definable E (fun _ : Fin 3 => 0)
      (fun args => model.GraphRankLe (args 0) (args 2)) := model.graphRankLe_defined 0 2 rfl
  have property : Definable E (fun _ : Fin 3 => 0) (fun args => R (args 0) (args 1)) :=
    relation.binaryRelation 0 1 rfl
  exact (model.isGraphType_defined _ 1).and (witnessType.imp (smaller.imp property.not)).all_first

theorem graphAvoidSet_exists
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    (parameter : V) : ∃set, S set ∧ ∀x, E x set ↔ model.GraphAvoid R parameter x :=
  model.set_exists (P := model.GraphAvoid R parameter)
    ((model.graphAvoid_defined relation).fix_first parameter)

noncomputable def graphAvoidSet
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    (parameter : V) : V := (model.graphAvoidSet_exists relation parameter).choose

theorem graphAvoid_spec
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    (parameter x : V) : E x (model.graphAvoidSet relation parameter) ↔ model.GraphAvoid R parameter x :=
  (model.graphAvoidSet_exists relation parameter).choose_spec.2 x

theorem graphAvoid_contained
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    (parameter : V) : ∀x, E x (model.graphAvoidSet relation parameter) → model.IsGraphType x :=
  fun x hx => ((model.graphAvoid_spec relation parameter x).mp hx).1

theorem graphAvoid_initial
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    (parameter : V) : model.GraphRankInitial (model.graphAvoidSet relation parameter) := by
  intro x member y typeY below
  obtain ⟨_,avoids⟩ := (model.graphAvoid_spec relation parameter x).mp member
  apply (model.graphAvoid_spec relation parameter y).mpr
  exact ⟨typeY,fun z typeZ rank => avoids z typeZ (model.graphRank_trans rank below)⟩

theorem graphAvoid_stable_iff_witness
    (stableFixed : ∀source, (∀x, E x source → model.IsGraphType x) → model.GraphStable source →
      model.GraphTransitive source → ∀x, E x source → model.GraphFixed x)
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    (parameter : V) : model.GraphStable (model.graphAvoidSet relation parameter) ↔
      ∃y, model.GraphFixed y ∧ R y parameter := by
  classical
  have dichotomy := model.graph_initial_stability stableFixed
    (model.graphAvoid_contained relation parameter) (model.graphAvoid_initial relation parameter)
  constructor
  · intro stable
    apply Classical.byContradiction
    intro noWitness
    have allFixed : ∀z, model.GraphFixed z → E z (model.graphAvoidSet relation parameter) := by
      intro z fixedZ
      apply (model.graphAvoid_spec relation parameter z).mpr
      refine ⟨fixedZ.1,?_⟩
      intro y typeY below property
      exact noWitness ⟨y,model.graphRank_initial_of_stableFixed stableFixed fixedZ typeY below,property⟩
    exact dichotomy.mp allFixed stable
  · rintro ⟨y,fixedY,property⟩
    apply Classical.byContradiction
    intro notStable
    have inside := dichotomy.mpr notStable y fixedY
    have avoids := ((model.graphAvoid_spec relation parameter y).mp inside).2
    exact avoids y fixedY.1 (model.graphRank_refl y) property

/-- The condition comparing a low avoidance set and the raised avoidance set
is stratified, even though fixedness itself is not. -/
def GraphProjectionCondition (R : V → V → Prop) (parameter : V) : Prop :=
  ∃raised, model.graphRaise parameter = raised ∧
    ∀z, model.GraphAvoid R raised z ↔ ∃y, model.GraphAvoid R parameter y ∧ model.graphRaise y = z

theorem graphProjectionCondition_defined
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1))) :
    Definable E (fun _ : Fin 1 => 0) (fun args => model.GraphProjectionCondition R (args 0)) := by
  let inner : Fin 4 → Int := Fin.cases 0 (Fin.cases 6 (Fin.cases 6 (fun _ => 0)))
  have low : Definable E inner (fun args => model.GraphAvoid R (args 3) (args 0)) :=
    (model.graphAvoid_defined relation).binaryRelation 3 0 rfl
  have raised : Definable E inner (fun args => model.graphRaise (args 0) = args 1) :=
    model.graphRaise_defined 0 1 rfl
  have image := (low.and raised).ex_first
  let middle : Fin 3 → Int := Fin.cases 6 (Fin.cases 6 (fun _ => 0))
  have high : Definable E middle (fun args => model.GraphAvoid R (args 1) (args 0)) :=
    (model.graphAvoid_defined relation).binaryRelation 1 0 rfl
  have equality := (high.iff image).all_first
  have parameterRaise : Definable E (Fin.cases 6 (fun _ : Fin 1 => 0))
      (fun args => model.graphRaise (args 1) = args 0) := model.graphRaise_defined 1 0 rfl
  exact (parameterRaise.and equality).ex_first

theorem graphProjectionCondition_iff_stable
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    {parameter : V} (fixed : model.GraphFixed parameter) :
    model.GraphProjectionCondition R parameter ↔ model.GraphStable (model.graphAvoidSet relation parameter) := by
  constructor
  · rintro ⟨raised,equal,condition⟩
    have same : raised = parameter := equal.symm.trans fixed.2
    rw [same] at condition
    intro z
    constructor
    · intro member
      obtain ⟨y,avoids,raises⟩ := (condition z).mp ((model.graphAvoid_spec relation parameter z).mp member)
      exact ⟨y,(model.graphAvoid_spec relation parameter y).mpr avoids,raises⟩
    · rintro ⟨y,member,raises⟩
      apply (model.graphAvoid_spec relation parameter z).mpr
      exact (condition z).mpr ⟨y,(model.graphAvoid_spec relation parameter y).mp member,raises⟩
  · intro stable
    refine ⟨parameter,fixed.2,?_⟩
    intro z
    constructor
    · intro avoids
      obtain ⟨y,member,raises⟩ := (stable z).mp ((model.graphAvoid_spec relation parameter z).mpr avoids)
      exact ⟨y,(model.graphAvoid_spec relation parameter y).mp member,raises⟩
    · rintro ⟨y,avoids,raises⟩
      apply (model.graphAvoid_spec relation parameter z).mp
      exact (stable z).mpr ⟨y,(model.graphAvoid_spec relation parameter y).mpr avoids,raises⟩

/-- An actual ambient set represents existential quantification over fixed
graph types, for every homogeneous stratified binary predicate with parameters. -/
theorem graph_projection_of_stableFixed
    (stableFixed : ∀source, (∀x, E x source → model.IsGraphType x) → model.GraphStable source →
      model.GraphTransitive source → ∀x, E x source → model.GraphFixed x)
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1))) :
    ∃projection, S projection ∧ ∀c, model.GraphFixed c →
      (E c projection ↔ ∃y, model.GraphFixed y ∧ R y c) := by
  obtain ⟨projection,setProjection,spec⟩ := model.set_exists
    (P := model.GraphProjectionCondition R) (model.graphProjectionCondition_defined relation)
  refine ⟨projection,setProjection,?_⟩
  intro c fixed
  exact (spec c).trans ((model.graphProjectionCondition_iff_stable relation fixed).trans
    (model.graphAvoid_stable_iff_witness stableFixed relation c))

end OpenTuring.Theory.NFU.SetModel
