module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.PrefixRankValues

public section

open OpenTuring.OmegaInterpretation
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.MembershipEndEmbedding
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem checked_graph_value (e : MembershipEndEmbedding V M) (A : V) (f : V → V)
    (d : ℒₛₑₜ-function₁[V] f) {i : V} (hi : i ∈ A) :
    value (e.toEmbedding (functionGraphOver A f d)) (e.toEmbedding i) = e.toEmbedding (f i) := by
  let T := functionGraphOver A f d
  have edge : (⟨i,f i⟩ₖ : V) ∈ T := (functionGraphOver_apply _ _ _ _ _).mpr ⟨hi,rfl⟩
  have fn : T ∈ range T ^ A := functionGraphOver_function _ _ _ _ fun k hk =>
    mem_range_of_kpair_mem ((functionGraphOver_apply _ _ _ _ _).mpr ⟨hk,rfl⟩)
  letI : IsFunction (e.toEmbedding T) := IsFunction.of_mem (e.map_function fn)
  exact value_of_entry ((e.edge_iff T _ _).mpr edge)

variable {cuts widths ranks : V} {height : Ordinal V}
variable (h : History cuts widths ranks height.val)
local notation "S" => posets h.graph
local notation "O" => orders h.graph
local notation "P[" i "]" => limitPoset S cuts i
local notation "R[" i "]" => limitOrder S O cuts i
variable (full : OrderLaws (limitPoset (posets h.graph) cuts height.val)
  (limitOrder (posets h.graph) (orders h.graph) cuts height.val) (topThread height.val))
variable (G : GroundGeneric (limitPoset (posets h.graph) cuts height.val)
  (Refines (limitOrder (posets h.graph) (orders h.graph) cuts height.val)))

/-- The full model can read the projected filters in a single internal
table. Its entries are independent of the external generic witnesses
used in the proof of the order projection. -/
theorem History.prefix_filter_table :
    letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
    let j := check full.2.1 G full.1 (topThread height.val)
    ∃ T : (GenericExtension full.2.1 G full.1), IsFunction T ∧ ∀ i : Ordinal V, i < height → ∀ p : PrefixValues h full G i,
      value T (j i.val) = p.filter := by
  letI := generic_extension_zf full.2.1 G full.1 full.2.2.1 full.2.2.2
  let e := checkEmbedding full.2.1 G full.1 full.2.2.1 full.2.2.2
  let j := e.toEmbedding
  let q (i : V) := P[i]
  let r (i : V) := R[i]
  let π (i : V) := restrictionGraph (P[height.val]) i
  have dq : ℒₛₑₜ-function₁[V] q :=
    DefinableFunction₃.comp (F := limitPoset) (hF := limitPoset_defines.to_definable)
      (DefinableFunction.const S) (DefinableFunction.const cuts) (DefinableFunction.projection 0)
  have dr : ℒₛₑₜ-function₁[V] r :=
    DefinableFunction₄.comp (F := limitOrder) (hF := limitOrder_defines.to_definable)
      (DefinableFunction.const S) (DefinableFunction.const O) (DefinableFunction.const cuts) (DefinableFunction.projection 0)
  have dπ : ℒₛₑₜ-function₁[V] π :=
    DefinableFunction₂.comp (F := restrictionGraph) (hF := restrictionGraph_definable)
      (DefinableFunction.const (P[height.val])) (DefinableFunction.projection 0)
  let QT := j (functionGraphOver height.val q dq)
  let RT := j (functionGraphOver height.val r dr)
  let projections := j (functionGraphOver height.val π dπ)
  obtain ⟨F,reads⟩ := generic_filter_set full.2.1 G full.1 (topThread height.val)
  let select (i : GenericExtension full.2.1 G full.1) :=
    projectedFilterValue F (value QT i) (value RT i) (value projections i)
  have dSelect : ℒₛₑₜ-function₁[GenericExtension full.2.1 G full.1] select := by
    have val (T : GenericExtension full.2.1 G full.1) : ℒₛₑₜ-function₁ (fun i => value T i) :=
      DefinableFunction₂.comp (F := value) (DefinableFunction.const T) (DefinableFunction.projection 0)
    exact DefinableFunction₄.comp (F := projectedFilterValue) (hF := projectedFilterValue_defines.to_definable)
      (DefinableFunction.const F) (val QT) (val RT) (val projections)
  have selected (i : Ordinal V) (hi : i < height) (p : PrefixValues h full G i) :
      IsProjectedFilter F (value QT (j i.val)) (value RT (j i.val)) (value projections (j i.val)) p.filter := by
    have qr : value QT (j i.val) = j (q i.val) := checked_graph_value e height.val q dq hi
    have rr : value RT (j i.val) = j (r i.val) := checked_graph_value e height.val r dr hi
    have pr : value projections (j i.val) = j (π i.val) := checked_graph_value e height.val π dπ hi
    have pi : π i.val ∈ q i.val ^ P[height.val] := restrictionGraph_function hi.le
    have proj (x : V) : p.generic.holds x ↔ x ∈ q i.val ∧ ∃ r, G.holds r ∧ Refines (R[i.val]) (value (π i.val) r) x :=
      (p.projects x).trans (and_congr_right fun _ => exists_congr fun t => and_congr_right fun gt => by
        rw [restrictionGraph_reads (G.condition _ gt)])
    change IsProjectedFilter F (value QT (j i.val)) (value RT (j i.val)) (value projections (j i.val)) p.filter
    rw [qr,rr,pr]
    exact checked_projectedFilter e pi G.condition proj reads p.reads
  let T := functionGraphOver (j height.val) select dSelect
  have tf : T ∈ range T ^ j height.val := functionGraphOver_function _ _ _ _ fun i hi =>
    mem_range_of_kpair_mem ((functionGraphOver_apply _ _ _ _ _).mpr ⟨hi,rfl⟩)
  letI : IsFunction T := IsFunction.of_mem tf
  refine ⟨T,inferInstance,fun i hi p => ?_⟩
  have domain := (e.mem_iff _ _).mpr hi
  have read : value T (j i.val) = select (j i.val) :=
    value_of_entry ((functionGraphOver_apply _ _ _ _ _).mpr ⟨domain,rfl⟩)
  have equal : select (j i.val) = p.filter := mem_ext_iff.mpr fun z =>
    (projectedFilterValue_reads _ _ _ _ z).trans ((selected i hi p z).symm)
  exact read.trans equal

end OpenTuring.SetTheory.Forcing.Iteration
