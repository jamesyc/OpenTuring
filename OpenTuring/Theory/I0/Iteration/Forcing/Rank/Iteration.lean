module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.LevySuccessor
public import OpenTuring.SetTheory.Forcing.Rank.LimitDefinitions
public import OpenTuring.SetTheory.Forcing.Rank.Splice

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs SetTheory.Replacement
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def columnDef (field : SetTheorySemisentence 2) : SetTheorySemisentence 2 :=
  “out h. ∃ D, !domain.dfn D h ∧ ∀ e, e ∈ out ↔
     ∃ i ∈ D, ∃ row x, !value.dfn row h i ∧ !field x row ∧ !kpair.dfn e i x”

private theorem column_defines (F : V → V) {field : SetTheorySemisentence 2} (d : ℒₛₑₜ-function₁[V] F via field) :
    ℒₛₑₜ-function₁[V] (ClosedChoice.projectHistory F d.to_definable) via columnDef field := by
  refine .mk fun v => ?_
  rw [mem_ext_iff]
  simp [columnDef,ClosedChoice.projectHistory,domain.defined.iff,value.defined.iff,kpair.defined.iff,d.iff,
    mem_parameterGraph,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

@[expose] noncomputable def posets (h : V) := ClosedChoice.projectHistory kpair.π₁ kpair.π₁.defined.to_definable h
@[expose] noncomputable def orders (h : V) := ClosedChoice.projectHistory kpair.π₂ kpair.π₂.defined.to_definable h

def posetsDef := columnDef kpair.π₁.dfn
def ordersDef := columnDef kpair.π₂.dfn

theorem posets_defines : ℒₛₑₜ-function₁[V] posets via posetsDef := column_defines _ kpair.π₁.defined
theorem orders_defines : ℒₛₑₜ-function₁[V] orders via ordersDef := column_defines _ kpair.π₂.defined

@[expose] noncomputable def topThread (height : V) : V := height ×ˢ ({∅} : V)

@[expose] noncomputable def stageAt (steps ords cuts i γ δ : V) : V :=
  let P := limitPoset steps cuts i
  let o := limitOrder steps ords cuts i
  let A := rankLevyName P o (topThread i) γ δ
  (⟨successorPoset P o A,successorOrder P o A⟩ₖ : V)

/-- A uniform stage operation has one set-sized history through any
ordinal of the model. The graph convention here uses value and domain. -/
theorem blueprint_history {k : Nat} {p : OpenTuring.SetTheory.Recursion.RecursionBlueprint k} (c : OpenTuring.SetTheory.Recursion.Construction V p)
    (params : Fin k → V) (height : Ordinal V) :
    ∃ h : V, Seq h ∧ domain h = height.val ∧ ∀ i ∈ height.val, value h i = c.map params (h ↾ i) := by
  obtain ⟨h,attempt,len⟩ := attempt_function_exists (c.map params) (c.map_definable params) height
  have dom := attempt.1.domain_eq.trans len
  letI := attempt.1.1
  exact ⟨h,attempt.1,dom,fun i hi => (attempt.2 i (len.symm ▸ hi) _).mp
    (function_value_entry (IsFunction.mem_function h) (dom.symm ▸ hi))⟩

/-- A thread examines only successor rows below its own length. -/
theorem limitPoset_congr {S T cuts height : V} (rows : ∀ i ∈ height, value S i = value T i) :
    limitPoset S cuts height = limitPoset T cuts height := by
  apply mem_ext_iff.mpr
  intro p
  rw [mem_limit,mem_limit]
  exact ⟨fun h => ⟨h.fn,h.length,fun i hi => rows i hi ▸ h.legal i hi,h.support⟩,
    fun h => ⟨h.fn,h.length,fun i hi => (rows i hi).symm ▸ h.legal i hi,h.support⟩⟩

theorem limitOrder_congr {S T R U cuts height : V} (rows : ∀ i ∈ height, value S i = value T i)
    (ords : ∀ i ∈ height, value R i = value U i) :
    limitOrder S R cuts height = limitOrder T U cuts height := by
  apply mem_ext_iff.mpr
  intro e
  rw [mem_limitOrder,mem_limitOrder,limitPoset_congr (cuts := cuts) rows]
  refine exists_congr fun p => and_congr_right fun _ => exists_congr fun q => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [ords i hi]

private theorem column_at (F : V → V) (d : ℒₛₑₜ-function₁[V] F) {h D : V} [IsFunction h]
    (length : domain h = D) {i : V} (hi : i ∈ D) : value (ClosedChoice.projectHistory F d h) i = F (value h i) := by
  have fn : h ∈ range h ^ D := length ▸ IsFunction.mem_function h
  exact ClosedChoice.project_at fn (fun z hz => (repl_spec d).mpr ⟨z,hz,rfl⟩) hi

structure History (cuts widths ranks height : V) where
  graph : V
  function : IsFunction graph
  length : domain graph = height
  row : ∀ i ∈ height, value graph i = stageAt (posets graph) (orders graph) cuts i (value widths i) (value ranks i)

theorem History.poset_at {cuts widths ranks height : V} (h : History cuts widths ranks height) {i : V} (hi : i ∈ height) :
    value (posets h.graph) i = kpair.π₁ (stageAt (posets h.graph) (orders h.graph) cuts i (value widths i) (value ranks i)) := by
  letI := h.function
  exact (column_at kpair.π₁ _ h.length hi).trans (congrArg kpair.π₁ (h.row i hi))

theorem History.order_at {cuts widths ranks height : V} (h : History cuts widths ranks height) {i : V} (hi : i ∈ height) :
    value (orders h.graph) i = kpair.π₂ (stageAt (posets h.graph) (orders h.graph) cuts i (value widths i) (value ranks i)) := by
  letI := h.function
  exact (column_at kpair.π₂ _ h.length hi).trans (congrArg kpair.π₂ (h.row i hi))

end OpenTuring.SetTheory.Forcing.Iteration
