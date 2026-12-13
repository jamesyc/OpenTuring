module
public import OpenTuring.SetTheory.Coding.DecodedElementarity
public import OpenTuring.Theory.I0.Iteration.Limit.CollapseClassIdentification
public import OpenTuring.SetTheory.Classes.RelativeConstructibleModel
public import OpenTuring.SetTheory.Classes.Coded.StageRecursion
public import OpenTuring.Theory.I0.Iteration.DerivedCompleteness
public import OpenTuring.Theory.I0.Iteration.Rank.RankCarrierCollapse
public import OpenTuring.Theory.I0.Iteration.Rank.RankGraphFunctions

public section

open OpenTuring.SetTheory.Classes (base_in_class class_mem relativeConstructibleStage stage_in_class)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint includeStage)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary restrictedGraph restrictedGraph_at)

open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.RelativeHierarchy
open OpenTuring.SetTheory.Graphs (value_of_entry)
open OpenTuring.SetTheory.Graphs (boundedRelationGraph boundedRelationGraph_reads)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {X U : V}
variable [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => ConstructiblePoint X
local notation "Carrier" => basePoint X

private theorem bounded_witness (filter : UltrafilterOn X U)
    (select : ∀ R : Point, Large U (fun t : Point => ∃ x ∈ Carrier, (⟨t, x⟩ₖ : Point) ∈ R) →
      ∃ g : Representative X, Large U (fun t => (⟨t, g.value t⟩ₖ : Point) ∈ R))
    (P : Point → Point → Prop) (defined : ℒₛₑₜ-relation P) {S : Point} {θ : Ordinal Point} {h : Point}
    (function : h ∈ S ^ (Carrier ×ˢ (θ : Point))) (onto : range h = S)
    (available : Large U (fun t : Point => ∃ y ∈ S, P t y)) :
    ∃ g : Representative X, Large U (fun t => P t (g.value t)) := by
  letI : IsFunction h := IsFunction.of_mem function
  letI := defined
  let candidate (x a : Point) := value h (⟨x, a⟩ₖ : Point)
  have candidateDef : ℒₛₑₜ-function₂ candidate :=
    DefinableFunction₂.comp (F := value) (DefinableFunction.const h)
      (DefinableFunction₂.comp (F := kpair) (DefinableFunction.projection 0) (DefinableFunction.projection 1))
  letI := candidateDef
  let Found (t x : Point) := ∃ a ∈ (θ : Point), P t (candidate x a)
  have foundDef : ℒₛₑₜ-relation Found := by
    have bounded : (ℒₛₑₜ).Definable (fun v : Fin 3 → Point => v 0 ∈ (θ : Point)) :=
      DefinableRel.comp (P := Membership.mem) (DefinableFunction.const (θ : Point)) (DefinableFunction.projection 0)
    have selected : (ℒₛₑₜ).Definable (fun v : Fin 3 → Point => P (v 1) (candidate (v 2) (v 0))) :=
      DefinableRel.comp (P := P) (DefinableFunction.projection 1)
        (DefinableFunction₂.comp (F := candidate) (DefinableFunction.projection 2) (DefinableFunction.projection 0))
    exact Definable.exs (bounded.and selected)
  let R := boundedRelationGraph Carrier Carrier Found foundDef
  have reads (t x : Point) : (⟨t, x⟩ₖ : Point) ∈ R ↔ t ∈ Carrier ∧ x ∈ Carrier ∧ Found t x :=
    boundedRelationGraph_reads
  obtain ⟨A, measured, witnesses⟩ := available
  have sub := (filter.2.1 A measured).1
  have candidates : Large U (fun t : Point => ∃ x ∈ Carrier, (⟨t, x⟩ₖ : Point) ∈ R) := by
    refine ⟨A, measured, fun t ht => ?_⟩
    obtain ⟨y, hy, accepts⟩ := witnesses t ht
    obtain ⟨q, entry⟩ := mem_range_iff.mp (onto.symm ▸ hy)
    obtain ⟨x, hx, a, ha, rfl⟩ := mem_prod_iff.mp (mem_of_mem_functions function entry).1
    have atA : candidate x a = y := value_of_entry entry
    exact ⟨x, hx, (reads t x).mpr ⟨sub t.val ht, hx, a, ha, atA.symm ▸ accepts⟩⟩
  obtain ⟨g, picked⟩ := select R candidates
  let OrdinalWitness (t a : Point) := a ∈ (θ : Point) ∧ P t (candidate (g.value t) a)
  have ordinalDef : ℒₛₑₜ-relation OrdinalWitness := by
    letI := g.value_defined
    have bounded : (ℒₛₑₜ).Definable (fun v : Fin 2 → Point => v 1 ∈ (θ : Point)) :=
      DefinableRel.comp (P := Membership.mem) (DefinableFunction.const (θ : Point)) (DefinableFunction.projection 1)
    have selected : (ℒₛₑₜ).Definable (fun v : Fin 2 → Point => P (v 0) (candidate (g.value (v 0)) (v 1))) :=
      DefinableRel.comp (P := P) (DefinableFunction.projection 0) (DefinableFunction₂.comp (F := candidate)
        (DefinableFunction₁.comp (F := g.value) (DefinableFunction.projection 0)) (DefinableFunction.projection 1))
    exact bounded.and selected
  have ordinals : Large U (fun t : Point => ∃ a, IsOrdinal a ∧ OrdinalWitness t a) := by
    apply large_mono picked
    intro t hit
    obtain ⟨a, ha, selected⟩ := ((reads t (g.value t)).mp hit).2.2
    exact ⟨a, θ.ordinal.of_mem ha, ha, selected⟩
  obtain ⟨index, works⟩ := ordinal_witness_on_large filter OrdinalWitness ordinalDef ordinals
  let out (t : Point) := candidate (g.value t) (index.value t)
  have outDef : ℒₛₑₜ-function₁ out :=
    DefinableFunction₂.comp (F := candidate) g.value_defined index.value_defined
  exact definable_witness_on_large filter P out outDef (large_mono works fun _ h => h.2.2)

/-- Once every constructible stage is enumerated by the carrier times
an ordinal, the rank-based selection extends to every existential formula. -/
theorem witnesses_of_stage_enumerations (γ : Ordinal V) (limit : OpenTuring.SetTheory.Rank.SuccClosed γ) {code : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (moved : ∃ x ∈ cumulativeLevel (γ.succ.succ : V), ¬ At (fun (a b : V) => a ∈ b) code x x)
    [(ConstructiblePoint (cumulativeLevel (γ.succ : V)))↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    let X := cumulativeLevel (γ.succ : V)
    let U := derivedMeasure X code (restrictedGraph code (cumulativeLevel (γ : V)))
    (∀ β : Ordinal V, StageEnumerable X β) →
    ExistentialWitnesses (X := X) U := by
  let X := cumulativeLevel (γ.succ : V)
  let U := derivedMeasure X code (restrictedGraph code (cumulativeLevel (γ : V)))
  dsimp only
  intro enumerate
  apply ExistentialWitnesses.of_selection
  intro n φ v witnesses
  have filter := (ultrafilter_eval X U).mp (ultrafilter_from_rank_embedding γ limit coded)
  obtain ⟨β, bounded⟩ := pointwise_witness_stage φ v
  let S : ConstructiblePoint X := ⟨relativeConstructibleStage X (β : V), stage_in_class X β⟩
  obtain ⟨θ, h, function, onto⟩ := enumerate β
  let P (t y : ConstructiblePoint X) := φ.eval (· ∈ ·) (Fin.cases y (fun i => (v i).value t))
  have available : Large U (fun t : ConstructiblePoint X => ∃ y ∈ S, P t y) := by
    obtain ⟨A, measured, applies⟩ := witnesses
    refine ⟨A, measured, fun t ht => ?_⟩
    obtain ⟨y, found⟩ := bounded t ((filter.2.1 A measured).1 _ ht) (applies t ht)
    exact ⟨includeStage X β y, y.property, found⟩
  exact bounded_witness filter (rank_witness_on_large γ limit coded moved) P
    (pointwise_witness_definable φ v) (θ := θ) function onto available

/-- The canonical rank measure has the full existential selection
property for the constructible ultrapower. -/
theorem derived_measure_has_witnesses (γ : Ordinal V) (limit : OpenTuring.SetTheory.Rank.SuccClosed γ) {code : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (moved : ∃ x ∈ cumulativeLevel (γ.succ.succ : V), ¬ At (fun (a b : V) => a ∈ b) code x x)
    [(ConstructiblePoint (cumulativeLevel (γ.succ : V)))↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    let X := cumulativeLevel (γ.succ : V)
    let U := derivedMeasure X code (restrictedGraph code (cumulativeLevel (γ : V)))
    ExistentialWitnesses (X := X) U := by
  have naturals : (ω : V) ⊆ cumulativeLevel (γ : V) :=
    subset_trans (RankStatement.embedding_height_infinite γ coded moved) (OpenTuring.SetTheory.Rank.ordinal_subset_level γ)
  exact witnesses_of_stage_enumerations γ limit coded moved (all_stages_enumerable γ limit naturals rfl)

/-- The rank-derived ultrapower has all local collapse values in an
ambient model of Dependent Choice. -/
theorem canonical_measure_has_values (γ : Ordinal V) (limit : OpenTuring.SetTheory.Rank.SuccClosed γ) {code : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (moved : ∃ x ∈ cumulativeLevel (γ.succ.succ : V), ¬ At (fun (a b : V) => a ∈ b) code x x)
    [(ConstructiblePoint (cumulativeLevel (γ.succ : V)))↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (dc : OpenTuring.SetTheory.Choice.PointedDC V) :
    let X := cumulativeLevel (γ.succ : V)
    let U := derivedMeasure X code (restrictedGraph code (cumulativeLevel (γ : V)))
    ∀ a, Admissible X a → ∃ y, ValueAt X U a y := by
  have naturals : (ω : V) ⊆ cumulativeLevel (γ : V) :=
    subset_trans (RankStatement.embedding_height_infinite γ coded moved) (OpenTuring.SetTheory.Rank.ordinal_subset_level γ)
  exact derived_local_values γ limit naturals coded (derived_seed γ limit coded).2 dc
    (derived_measure_has_witnesses γ limit coded moved)

/-- The canonical collapse fixes the rank carrier and its height and
extends the prescribed rank graph on all members of the carrier. -/
theorem canonical_collapse_rank (γ : Ordinal V) (limit : OpenTuring.SetTheory.Rank.SuccClosed γ) {code : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (moved : ∃ x ∈ cumulativeLevel (γ.succ.succ : V), ¬ At (fun (a b : V) => a ∈ b) code x x)
    (dc : OpenTuring.SetTheory.Choice.PointedDC V) :
    let X := cumulativeLevel (γ.succ : V)
    let U := derivedMeasure X code (restrictedGraph code (cumulativeLevel (γ : V)))
    MapAt X U X X ∧ MapAt X U (γ : V) (γ : V) ∧
      ∀ x ∈ X, ∀ y, MapAt X U x y ↔ At (fun (a b : V) => a ∈ b) code x y := by
  let X := cumulativeLevel (γ.succ : V)
  letI := OpenTuring.SetTheory.Classes.class_zf X
  have witnesses := derived_measure_has_witnesses γ limit coded moved
  have values := canonical_measure_has_values γ limit coded moved dc
  have fixed := rank_collapse_fixes_carrier γ limit coded moved witnesses values
  have graph := rank_collapse_carrier_map γ limit coded moved witnesses values
  obtain ⟨height, atHeight⟩ := rank_graph_fixes_height γ coded
  exact ⟨fixed.1, (graph (γ : V) height (γ : V)).mpr atHeight, graph⟩

theorem canonical_collapse_identifies (γ : Ordinal V) (limit : OpenTuring.SetTheory.Rank.SuccClosed γ) {code : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (moved : ∃ x ∈ cumulativeLevel (γ.succ.succ : V), ¬ At (fun (a b : V) => a ∈ b) code x x)
    (dc : OpenTuring.SetTheory.Choice.PointedDC V) :
    let X := cumulativeLevel (γ.succ : V)
    let U := derivedMeasure X code (restrictedGraph code (cumulativeLevel (γ : V)))
    ∀ x : V, (∃ a, Admissible X a ∧ ValueAt X U a x) ↔ OpenTuring.SetTheory.Classes.RelativeConstructible X x := by
  let X := cumulativeLevel (γ.succ : V)
  let U := derivedMeasure X code (restrictedGraph code (cumulativeLevel (γ : V)))
  letI := OpenTuring.SetTheory.Classes.class_zf X
  have filter : UltrafilterOn X U := (ultrafilter_eval X U).mp (ultrafilter_from_rank_embedding γ limit coded)
  exact identify_collapse_class (OpenTuring.SetTheory.Rank.level_transitive γ.succ) filter (derived_measure_has_witnesses γ limit coded moved)
    (canonical_measure_has_values γ limit coded moved dc) (canonical_collapse_rank γ limit coded moved dc).1

theorem canonical_realizes_ultrapower (γ : Ordinal V) (limit : OpenTuring.SetTheory.Rank.SuccClosed γ) {code : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (moved : ∃ x ∈ cumulativeLevel (γ.succ.succ : V), ¬ At (fun (a b : V) => a ∈ b) code x x)
    (dc : OpenTuring.SetTheory.Choice.PointedDC V) :
    let X := cumulativeLevel (γ.succ : V)
    let U := derivedMeasure X code (restrictedGraph code (cumulativeLevel (γ : V)))
    OpenTuring.Theory.I0.realizesUltrapowerDef.Evalb ![X, U] := by
  let X := cumulativeLevel (γ.succ : V)
  let U := derivedMeasure X code (restrictedGraph code (cumulativeLevel (γ : V)))
  letI := OpenTuring.SetTheory.Classes.class_zf X
  have filter : UltrafilterOn X U := (ultrafilter_eval X U).mp (ultrafilter_from_rank_embedding γ limit coded)
  have witnesses := derived_measure_has_witnesses γ limit coded moved
  have values := canonical_measure_has_values γ limit coded moved dc
  have identifies := canonical_collapse_identifies γ limit coded moved dc
  exact realizes_from_local_values filter witnesses
    (fun a admissible => by
      obtain ⟨x, value⟩ := values a admissible
      exact ⟨x, (identifies x).mp ⟨a, admissible, value⟩, value⟩)
    (fun x h => (identifies x).mpr h)

/-- The restriction of the canonical collapse map to the lower rank is
the original seed. Its graph belongs to the constructible class. -/
theorem canonical_proper_restriction (γ : Ordinal V) (limit : OpenTuring.SetTheory.Rank.SuccClosed γ) {code : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (moved : ∃ x ∈ cumulativeLevel (γ.succ.succ : V), ¬ At (fun (a b : V) => a ∈ b) code x x)
    (dc : OpenTuring.SetTheory.Choice.PointedDC V) :
    let W := cumulativeLevel (γ : V)
    let X := cumulativeLevel (γ.succ : V)
    let seed := restrictedGraph code W
    let U := derivedMeasure X code seed
    Restricts X U W W seed ∧ OpenTuring.SetTheory.Classes.RelativeConstructible X seed := by
  let W := cumulativeLevel (γ : V)
  let X := cumulativeLevel (γ.succ : V)
  let seed := restrictedGraph code W
  let U := derivedMeasure X code seed
  obtain ⟨seedCode, inside⟩ := derived_seed γ limit coded
  obtain ⟨f, reads, _⟩ := seedCode.decoded_elementary
  have restricts := (canonical_collapse_rank γ limit coded moved dc).2.2
  have memX : W ⊆ X := OpenTuring.SetTheory.Rank.cumulativeLevel_mono (le_of_lt γ.lt_succ)
  refine ⟨⟨?_, ?_⟩, class_mem (base_in_class X) inside⟩
  · exact restrict_graph_idempotent W code ▸ restricted_function seedCode
  · intro x hx y
    rw [restricts x (memX x hx) y, restrictedGraph_at, and_iff_right hx]
    refine ⟨And.right, fun edge => ⟨?_, edge⟩⟩
    let a : OpenTuring.SetTheory.Coding.AssignmentCode.Domain (fun (a b : V) => a ∈ b) W := ⟨x, hx⟩
    have inGraph := ((restrictedGraph_at code W x (f a).val).mp ((reads.at_iff a _).mpr rfl)).2.2
    obtain ⟨z, _, spec⟩ := rank_carrier_graph γ coded (memX x hx)
    exact ((spec y).mp edge).symm ▸ (((spec _).mp inGraph) ▸ (f a).property)

end OpenTuring.Theory.I0.Iteration
