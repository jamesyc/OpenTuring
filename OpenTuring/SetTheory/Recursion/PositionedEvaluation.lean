module
public import OpenTuring.SetTheory.Recursion.ParameterRecursion
public import OpenTuring.SetTheory.Graphs.HistoryProjection

/-! Represented evaluation of binary codes at positions in a represented
window. Every update constructs an actual row by Replacement; ordinal
recursion supplies the entire earlier table. Child positions may lie outside
the window, in which case the declared default is used. The construction is
uniform in the encoded context and makes no external finiteness assumption. -/
@[expose] public section
namespace OpenTuring.SetTheory.Recursion.PositionedEvaluation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.SetTheory.Replacement
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

structure BinaryDecoder (V : Type) [SetStructure V] where
  recognized : V → Prop
  first : V → V
  second : V → V
  recognized_defined : ℒₛₑₜ-predicate[V] recognized
  first_defined : ℒₛₑₜ-function₁[V] first
  second_defined : ℒₛₑₜ-function₁[V] second
  decreases : ∀ code, IsOrdinal code → recognized code → first code ∈ code ∧ second code ∈ code

structure Algebra (V : Type) [SetStructure V] where
  positions : V → V
  default : V → V → V
  firstPosition : V → V → V → V
  secondPosition : V → V → V → V
  select : V → V → V → V → V → V
  positions_defined : ℒₛₑₜ-function₁[V] positions
  default_defined : ℒₛₑₜ-function₂[V] default
  firstPosition_defined : ℒₛₑₜ-function₃[V] firstPosition
  secondPosition_defined : ℒₛₑₜ-function₃[V] secondPosition
  select_defined : Language.DefinableFunction ℒₛₑₜ
    (fun values : Fin 5 → V => select (values 0) (values 1) (values 2) (values 3) (values 4))

variable (decoder : BinaryDecoder V) (algebra : Algebra V)

def Ready (context code position : V) : Prop :=
  decoder.recognized code ∧ algebra.firstPosition context code position ∈ algebra.positions context ∧
    algebra.secondPosition context code position ∈ algebra.positions context

theorem ready_defined : ℒₛₑₜ-relation₃[V] (Ready decoder algebra) := by
  let _ := decoder.recognized_defined
  let _ := algebra.positions_defined
  let _ := algebra.firstPosition_defined
  let _ := algebra.secondPosition_defined
  unfold Ready
  definability

noncomputable def rowMap (state position : V) : V := by
  classical
  let context := kpair.π₁ state
  let history := kpair.π₂ state
  let code := lh history
  exact if Ready decoder algebra context code position then
    algebra.select context code position
      (value (znth history (decoder.first code)) (algebra.firstPosition context code position))
      (value (znth history (decoder.second code)) (algebra.secondPosition context code position))
    else algebra.default context position

theorem rowMap_defined : ℒₛₑₜ-function₂[V] (rowMap decoder algebra) := by
  classical
  let _ := ready_defined decoder algebra
  let _ := decoder.first_defined
  let _ := decoder.second_defined
  let _ := algebra.firstPosition_defined
  let _ := algebra.secondPosition_defined
  let _ := algebra.select_defined
  let _ := algebra.default_defined
  have selection : ℒₛₑₜ-function₂[V] (fun state position =>
      algebra.select (kpair.π₁ state) (lh (kpair.π₂ state)) position
        (value (znth (kpair.π₂ state) (decoder.first (lh (kpair.π₂ state))))
          (algebra.firstPosition (kpair.π₁ state) (lh (kpair.π₂ state)) position))
        (value (znth (kpair.π₂ state) (decoder.second (lh (kpair.π₂ state))))
          (algebra.secondPosition (kpair.π₁ state) (lh (kpair.π₂ state)) position))) :=
    Language.DefinableFunction₅.comp (hF := algebra.select_defined)
      (by definability) (by definability) (by definability) (by definability) (by definability)
  let _ := selection
  have encoded : ℒₛₑₜ-relation₃[V] (fun output state position =>
      (Ready decoder algebra (kpair.π₁ state) (lh (kpair.π₂ state)) position ∧
        output = algebra.select (kpair.π₁ state) (lh (kpair.π₂ state)) position
          (value (znth (kpair.π₂ state) (decoder.first (lh (kpair.π₂ state))))
            (algebra.firstPosition (kpair.π₁ state) (lh (kpair.π₂ state)) position))
          (value (znth (kpair.π₂ state) (decoder.second (lh (kpair.π₂ state))))
            (algebra.secondPosition (kpair.π₁ state) (lh (kpair.π₂ state)) position))) ∨
      (¬Ready decoder algebra (kpair.π₁ state) (lh (kpair.π₂ state)) position ∧
        output = algebra.default (kpair.π₁ state) position)) := by definability
  exact encoded.of_iff fun values => by
    change values 0 = rowMap decoder algebra (values 1) (values 2) ↔ _
    unfold rowMap
    by_cases ready : Ready decoder algebra (kpair.π₁ (values 1)) (lh (kpair.π₂ (values 1))) (values 2) <;>
      simp [ready]

noncomputable def step (context history : V) : V :=
  parameterGraph (rowMap decoder algebra) (rowMap_defined decoder algebra)
    (algebra.positions context) (⟨context,history⟩ₖ : V)

theorem step_defined : ℒₛₑₜ-function₂[V] (step decoder algebra) := by
  let _ := parameterGraph_definable (rowMap decoder algebra) (rowMap_defined decoder algebra)
  let _ := algebra.positions_defined
  unfold step
  definability

noncomputable def row (context code : V) : V :=
  parameterRec (step decoder algebra) (step_defined decoder algebra) context code

theorem row_defined : ℒₛₑₜ-function₂[V] (row decoder algebra) :=
  parameterRec_defined (step decoder algebra) (step_defined decoder algebra)

noncomputable def eval (context code position : V) : V := value (row decoder algebra context code) position

theorem eval_defined : ℒₛₑₜ-function₃[V] (eval decoder algebra) := by
  let _ := row_defined decoder algebra
  unfold eval
  definability

open Classical in
theorem eval_equation (context : V) (code : Ordinal V) {position : V}
    (inside : position ∈ algebra.positions context) :
    eval decoder algebra context code position =
      if Ready decoder algebra context code position then
        algebra.select context code position
          (eval decoder algebra context (decoder.first code) (algebra.firstPosition context code position))
          (eval decoder algebra context (decoder.second code) (algebra.secondPosition context code position))
      else algebra.default context position := by
  classical
  obtain ⟨history,_,length,earlier,computed⟩ :=
    parameterRec_history (step decoder algebra) (step_defined decoder algebra) context code
  unfold eval row
  rw [computed,step,parameterGraph_value _ _ _ _ inside]
  simp only [rowMap,kpair.π₁_kpair,kpair.π₂_kpair,length]
  by_cases ready : Ready decoder algebra context code position
  · have children := decoder.decreases code code.ordinal ready.1
    simp only [ready,ite_eq_left,earlier _ children.1,earlier _ children.2]
  · simp only [ready,ite_eq_right,not_false_eq_true]

theorem eval_default (context : V) (code : Ordinal V) {position : V}
    (inside : position ∈ algebra.positions context)
    (missing : ¬Ready decoder algebra context code position) :
    eval decoder algebra context code position = algebra.default context position := by
  classical
  rw [eval_equation decoder algebra context code inside,ite_eq_right missing]

theorem eval_branch (context : V) (code : Ordinal V) {position : V}
    (inside : position ∈ algebra.positions context) (ready : Ready decoder algebra context code position) :
    eval decoder algebra context code position =
      algebra.select context code position
        (eval decoder algebra context (decoder.first code) (algebra.firstPosition context code position))
        (eval decoder algebra context (decoder.second code) (algebra.secondPosition context code position)) := by
  classical
  rw [eval_equation decoder algebra context code inside,ite_eq_left ready]

end OpenTuring.SetTheory.Recursion.PositionedEvaluation
