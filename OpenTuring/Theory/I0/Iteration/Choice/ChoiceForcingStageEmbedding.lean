module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankLift

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.RankForcing

open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.SetAssignments (PreservesSatisfaction at_iff_mem_kpair)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A reflected graph induces the stage map on a restricted generic when
it fixes small conditions and maps the three named parameters. -/
theorem embedding_of_restricted_generic (C D : Stage V) {e : V}
    (fn : e ∈ cumulativeLevel D.height.val ^ cumulativeLevel C.height.val)
    (preserves : PreservesSatisfaction (cumulativeLevel C.height.val) (cumulativeLevel D.height.val) e)
    (names : value e C.names.val = D.names.val)
    (conditions : value e C.conditions.val = D.conditions.val)
    (order : value e C.order.val = D.order.val)
    (fixed : ∀ p ∈ C.conditions.val, value e p = p)
    (restricted : ∀ p, C.generic.holds p → D.generic.holds p) :
    ∃ J : StageEmbedding C D, ∀ p : C.Point, (J.map p).val = value e p.val := by
  have entry (p : C.Point) : (⟨p.val,value e p.val⟩ₖ : V) ∈ e :=
    function_value_entry fn p.property
  let f (p : C.Point) : D.Point := ⟨value e p.val,(mem_of_mem_functions fn (entry p)).2⟩
  refine ⟨⟨f,fun φ v => OpenTuring.SetTheory.formula_eval_of_coded_map preserves φ v (f ∘ v)
    (fun i => (at_iff_mem_kpair _ _ _).mpr (entry (v i))),
    Subtype.ext names,Subtype.ext conditions,Subtype.ext order,?_⟩,fun _ => rfl⟩
  intro p hp
  change D.generic.holds (value e p.val)
  rw [fixed _ (C.generic.condition _ hp)]
  exact restricted _ hp

/-- A captured target name whose value as a ground parameter lies in
the target pool has a preimage in the source pool. -/
theorem name_of_captured_parameter {C D : Stage V} (J : StageEmbedding C D)
    (p : C.Point) (name : D.Name) (image : (J.map p).val = name.val) :
    ∃ a : C.Name, J.mapName a = name := by
  have hin : (J.map p).val ∈ (J.map C.names).val := by
    rw [J.names,image]
    exact name.property
  let a : C.Name := ⟨p.val,(J.map_mem p C.names).mpr hin⟩
  exact ⟨a,Subtype.ext image⟩

end OpenTuring.SetTheory.Forcing.RankForcing
