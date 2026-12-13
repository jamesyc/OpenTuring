module
public import OpenTuring.SetTheory.Coding.DecodedElementarity
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Ultrapower.CarrierRepresentatives
public import OpenTuring.SetTheory.Graphs.DefinableGraphs
public import OpenTuring.Theory.I0.Iteration.Ultrapower.UltrapowerEvaluation
public import OpenTuring.Theory.I0.Iteration.Rank.RankCriticalPoint

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible base_in_class class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At Domain)

open OpenTuring.SetTheory.Rank (cumulativeLevel mem_cumulativeLevel)
open OpenTuring.SetTheory.Coding.SetAssignments (at_defines at_iff_mem_kpair At_definable)
open OpenTuring.SetTheory.Graphs (atDef)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (a b : V) => a ∈ b)

attribute [local irreducible] MapAt

theorem Witness.carrier_eq_power_lower {height κ W X U graph : V} (w : Witness height κ W X U graph) :
    X = ℘ W :=
  w.carrier.trans ((OpenTuring.SetTheory.Rank.level_succ w.heightOrdinal.toOrdinal).trans
    (congrArg (fun z : V => ℘ z) w.lowerLevel.symm))

theorem Witness.naturals_below_height {height κ W X U graph : V} (w : Witness height κ W X U graph) :
    (ω : V) ⊆ cumulativeLevel height := by
  have bound : Ordinal.ω (V := V) ≤ w.criticalOrdinal.toOrdinal :=
    le_of_not_gt (fun h => w.critical_not_natural h)
  exact subset_trans (bound.trans (le_of_lt (show w.criticalOrdinal.toOrdinal < w.heightOrdinal.toOrdinal from w.below)))
    (OpenTuring.SetTheory.Rank.ordinal_subset_level w.heightOrdinal.toOrdinal)

theorem Witness.lowerPoint_val {height κ W X U graph : V} (w : Witness height κ W X U graph)
    [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : (⋃ˢ basePoint X).val = W := by
  rw [TransitiveClass.sUnion_val]
  change ⋃ˢ X = W
  rw [w.carrier_eq_power_lower, RelativeSetOperations.union_power]

theorem Witness.classMap_lower {height κ W X U graph : V} (w : Witness height κ W X U graph)
    [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : w.classMap (⋃ˢ basePoint X) = ⋃ˢ basePoint X := by
  have mapped := SetTheoryMap.preservesFunction w.classMap_elementary sUnion.defined ![basePoint X]
  change w.classMap (⋃ˢ basePoint X) = ⋃ˢ (w.classMap (basePoint X)) at mapped
  rwa [w.classMap_carrier] at mapped

theorem Witness.seed_mem_carrier {height κ W X U graph : V} (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) : graph ∈ X := by
  rw [w.carrier_eq_power_lower, mem_power_iff]
  intro xy entry
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function w.restriction.1 xy entry)
  exact w.lowerLevel.symm ▸ pair_at_limit w.heightOrdinal.toOrdinal closed (w.lowerLevel ▸ hx) (w.lowerLevel ▸ hy)

private theorem Witness.proper_seed_recovers {height κ W X U graph : V} (w : Witness height κ W X U graph)
    (a : ConstructiblePoint X) (inside : a.val ∈ X) :
    boundedPreimage W graph (w.classMap a).val = a.val := by
  have sub : a.val ⊆ W := mem_power_iff.mp (w.carrier_eq_power_lower ▸ inside)
  have lowerIn : RelativeConstructible X W :=
    class_mem (base_in_class X) (w.carrier_eq_power_lower.symm ▸ self_mem_power W)
  apply mem_ext_iff.mpr
  intro t
  rw [mem_boundedPreimage_at]
  have reads {y : V} (ht : t ∈ W) (edge : At E graph t y) :
      t ∈ a.val ↔ y ∈ (w.classMap a).val :=
    w.map_mem_iff (class_mem lowerIn ht) a.property ((w.codedRestriction.2 t ht y).mp edge) (w.classMap_at a)
  constructor
  · rintro ⟨ht, y, hy, edge⟩
    exact (reads ht edge).mpr hy
  · intro ht
    obtain ⟨y, edge, _⟩ := exists_unique_of_mem_function w.restriction.1 t (sub t ht)
    have atY := (at_iff_mem_kpair graph t y).mpr edge
    exact ⟨sub t ht, y, (reads (sub t ht) atY).mp ht, atY⟩

/-- Every carrier point has a representative taking values in the carrier,
using bounded pullback along the proper lower graph. -/
theorem Witness.proper_seed_represents_carrier {height κ W X U graph : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    let s : ConstructiblePoint X := ⟨graph, w.proper⟩
    ∀ a : ConstructiblePoint X, a.val ∈ X →
      ∃ f : Representative X, f.graph ∈ (basePoint X) ^ (basePoint X) ∧
        At (fun x y : ConstructiblePoint X => x ∈ y) (w.classMap f.graph) s a := by
  letI := class_zf X
  let C := basePoint X
  let lower := ⋃ˢ C
  let s : ConstructiblePoint X := ⟨graph, w.proper⟩
  have fixed : w.classMap C = C := w.classMap_carrier
  have lowerVal : lower.val = W := w.lowerPoint_val
  have lowerFixed : w.classMap lower = lower := w.classMap_lower
  dsimp only
  intro a inC
  let p := preimageRepresentative lower a
  have original : IsPreimageGraph C lower a p.graph := by
    refine ⟨p.class_function, fun t inside => ?_⟩
    have value := preimageRepresentative_point lower a t inside
    have atT := (p.value_at t _ inside).mp value.symm
    exact (at_iff_mem_kpair _ _ _).mp ((class_at_iff p.graph t _).mpr atT)
  have into : p.graph ∈ C ^ C := by
    apply mem_function_of_mem_function_of_subset original.1
    intro y hy
    obtain ⟨t, edge⟩ := mem_range_iff.mp hy
    have inside := (mem_of_mem_functions original.1 edge).1
    letI := IsFunction.of_mem original.1
    have value := IsFunction.unique edge (original.2 t inside)
    have inPower : y.val ∈ ℘ W := by
      rw [value, class_preimage_val, lowerVal, mem_power_iff]
      exact fun _ hit => (mem_boundedPreimage_at.mp hit).1
    change y.val ∈ X
    exact w.carrier_eq_power_lower.symm ▸ inPower
  refine ⟨p, into, ?_⟩
  have mapped := (SetTheoryMap.relation w.classMap_elementary preimageGraph_defines ![C, lower, a, p.graph]).mp original
  change IsPreimageGraph (w.classMap C) (w.classMap lower) (w.classMap a) (w.classMap p.graph) at mapped
  rw [fixed, lowerFixed] at mapped
  have edge := mapped.2 s (w.seed_mem_carrier closed)
  have reads : boundedPreimage lower s (w.classMap a) = a := Subtype.ext (by
    rw [class_preimage_val, lowerVal]
    exact w.proper_seed_recovers a inC)
  rw [reads] at edge
  exact (at_iff_mem_kpair _ _ _).mpr edge

/-- The proper lower graph already generates the collapsed identity.
Every representative can then be evaluated at the recovered index. -/
theorem Witness.proper_seed_recovers_evaluation_point {height κ W X U graph : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    let s : ConstructiblePoint X := ⟨graph, w.proper⟩
    ∃ a : ConstructiblePoint X, a.val ∈ X ∧
      (∃ f : Representative X, f.graph ∈ (basePoint X) ^ (basePoint X) ∧
        At (fun x y : ConstructiblePoint X => x ∈ y) (w.classMap f.graph) s a) ∧
      ∀ g : Representative X, At (fun x y : ConstructiblePoint X => x ∈ y) (w.classMap g.graph) a (w.ultrapowerValue g) := by
  letI := class_zf X
  obtain ⟨a, inC, evaluations⟩ := w.ultrapower_evaluation_point
  exact ⟨a, inC, w.proper_seed_represents_carrier closed a inC, evaluations⟩

/-- Every value of the proper ultrapower is the image of a
constructible function evaluated at the lower graph. -/
theorem Witness.proper_seed_generates {height κ W X U graph : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    ∀ y : ConstructiblePoint X, ∃ f : Representative X,
      At (fun x y : ConstructiblePoint X => x ∈ y) (w.classMap f.graph) ⟨graph, w.proper⟩ y := by
  letI := class_zf X
  let C := basePoint X
  obtain ⟨a, _, ⟨index, indexFn, atIndex⟩, evaluations⟩ := w.proper_seed_recovers_evaluation_point closed
  intro y
  obtain ⟨r, rfl⟩ := w.ultrapowerValue_onto y
  let p := SetTheory.compose index.graph r.graph
  have total : p ∈ range r.graph ^ C := compose_function indexFn r.class_function
  let f : Representative X := ⟨p, mem_function_range_of_mem_function ((class_function_iff p C (range r.graph)).mp total)⟩
  have mapped := SetTheoryMap.preservesFunction w.classMap_elementary OpenTuring.SetTheory.Graphs.compose_defines ![index.graph, r.graph]
  change w.classMap p = SetTheory.compose (w.classMap index.graph) (w.classMap r.graph) at mapped
  refine ⟨f, (at_iff_mem_kpair _ _ _).mpr ?_⟩
  change _ ∈ w.classMap p
  rw [mapped, kpair_mem_compose_iff]
  exact ⟨a, (at_iff_mem_kpair _ _ _).mp atIndex, (at_iff_mem_kpair _ _ _).mp (evaluations r)⟩

/-- Membership read from the lower graph when extending its action to a carrier point. -/
@[expose] def CarrierLiftReads (lower graph A b : V) : Prop :=
  ∃ d ∈ lower, ∃ z, At E graph (A ∩ d) z ∧ b ∈ z

private theorem carrierLiftReads_definable (lower : V) : ℒₛₑₜ-relation₃[V] (CarrierLiftReads lower) := by
  letI := At_definable (V := V)
  have edge : (ℒₛₑₜ).Definable (fun v : Fin 5 → V => At E (v 2) (v 3 ∩ v 1) (v 0)) :=
    DefinableRel₃.comp (P := At E) (DefinableFunction.projection 2)
      (DefinableFunction₂.comp (F := Inter.inter) (DefinableFunction.projection 3) (DefinableFunction.projection 1))
      (DefinableFunction.projection 0)
  have hit : (ℒₛₑₜ).Definable (fun v : Fin 5 → V => v 4 ∈ v 0) :=
    DefinableRel.comp (P := Membership.mem) (DefinableFunction.projection 0) (DefinableFunction.projection 4)
  have bounded : (ℒₛₑₜ).Definable (fun v : Fin 4 → V => v 0 ∈ lower) :=
    DefinableRel.comp (P := Membership.mem) (DefinableFunction.const lower) (DefinableFunction.projection 0)
  exact Definable.exs (bounded.and (Definable.exs (edge.and hit)))

/-- Canonical extension of the graph on the lower rank, evaluated at
one point of the carrier. -/
@[expose] noncomputable def carrierLift (lower graph A : V) : V :=
  sep lower (CarrierLiftReads lower graph A) (by
    letI := carrierLiftReads_definable lower
    exact DefinableRel₃.comp (P := CarrierLiftReads lower) (DefinableFunction.const graph)
      (DefinableFunction.const A) (DefinableFunction.projection 0))

private theorem mem_carrierLift {lower graph A b : V} :
    b ∈ carrierLift lower graph A ↔ b ∈ lower ∧ CarrierLiftReads lower graph A b := mem_sep_iff

@[expose] def carrierLiftDef : SetTheorySemisentence 4 :=
  “y low g a. ∀ b, b ∈ y ↔ b ∈ low ∧ ∃ d ∈ low, ∃ z input,
    !inter.dfn input a d ∧ !atDef g input z ∧ b ∈ z”

theorem carrierLift_defines : ℒₛₑₜ-function₃[V] carrierLift via carrierLiftDef := by
  refine .mk fun v => ?_
  change carrierLiftDef.Evalb v ↔ v 0 = carrierLift (v 1) (v 2) (v 3)
  rw [mem_ext_iff]
  simp [carrierLiftDef, mem_carrierLift, CarrierLiftReads, inter.defined.iff, at_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem carrierLift_definable (lower : V) : ℒₛₑₜ-function₂[V] (carrierLift lower) := by
  letI := (carrierLift_defines (V := V)).to_definable
  exact DefinableFunction₃.comp (F := carrierLift) (DefinableFunction.const lower)
    (DefinableFunction.projection 0) (DefinableFunction.projection 1)

theorem carrierLift_diagonal_definable (lower : V) : ℒₛₑₜ-function₁[V] (fun p => carrierLift lower p p) := by
  letI := carrierLift_definable lower
  exact DefinableFunction₂.comp (F := carrierLift lower) (DefinableFunction.projection 0) (DefinableFunction.projection 0)

noncomputable def carrierGraph (lower C seed : V) : V :=
  OpenTuring.SetTheory.Graphs.parameterGraph (carrierLift lower) (carrierLift_definable lower) C seed

def carrierGraphDef : SetTheorySemisentence 4 :=
  “g low C seed. ∀ e, e ∈ g ↔ ∃ a ∈ C, ∃ b, !carrierLiftDef b low seed a ∧ !kpair.dfn e a b”

theorem carrierGraph_defines : ℒₛₑₜ-function₃[V] carrierGraph via carrierGraphDef := by
  refine .mk fun v => ?_
  change carrierGraphDef.Evalb v ↔ v 0 = carrierGraph (v 1) (v 2) (v 3)
  rw [mem_ext_iff]
  simp [carrierGraphDef, carrierGraph, OpenTuring.SetTheory.Graphs.mem_parameterGraph, carrierLift_defines.iff,
    kpair.defined.iff, Matrix.comp_vecCons', Function.comp_def,
    Matrix.vec_single_eq_const]

theorem carrierGraph_definable (lower C : V) : ℒₛₑₜ-function₁[V] (carrierGraph lower C) := by
  letI := (carrierGraph_defines (V := V)).to_definable
  exact DefinableFunction₃.comp (F := carrierGraph) (DefinableFunction.const lower)
    (DefinableFunction.const C) (DefinableFunction.projection 0)

set_option maxHeartbeats 400000 in
/-- A proper embedding's action on the carrier is computed in its
constructible class from its given graph on the lower rank. -/
private theorem Witness.carrier_graph_and_lift {height κ W X U graph : V} (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    let C := basePoint X
    ∃ g, RelativeConstructible X g ∧ Restricts X U X X g ∧
      ∀ a ∈ C, w.classMap a = carrierLift (⋃ˢ C) (⟨graph, w.proper⟩ : ConstructiblePoint X) a := by
  let γ := w.heightOrdinal.toOrdinal
  have rank : W = cumulativeLevel (γ : V) := w.lowerLevel
  have carrier : X = ℘ W := w.carrier_eq_power_lower
  have XT : IsTransitive X := w.carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive γ.succ
  have lowerIn : W ∈ X := carrier.symm ▸ self_mem_power W
  have subset : W ⊆ X := XT.transitive W lowerIn
  have covered := w.lower_map_cofinal closed
  obtain ⟨h, _, coded, entries⟩ := w.restricts_fixed_transitive (base_in_class X) XT w.fixesCarrier
  obtain ⟨j, reads, elementary⟩ := coded.decoded_elementary
  letI := class_zf X
  let C := basePoint X
  let lower : ConstructiblePoint X := ⟨W, class_mem C.property lowerIn⟩
  let restriction : ConstructiblePoint X := ⟨graph, w.proper⟩
  let R (a y : ConstructiblePoint X) :=
    y ∈ C ∧ ∀ b ∈ lower, b ∈ y ↔ CarrierLiftReads lower restriction a b
  have defined : ℒₛₑₜ-relation R := by
    let P := ConstructiblePoint X
    letI := carrierLiftReads_definable lower
    have reads : (ℒₛₑₜ).Definable (fun v : Fin 3 → P => CarrierLiftReads lower restriction (v 1) (v 0)) :=
      DefinableRel₃.comp (P := CarrierLiftReads lower) (DefinableFunction.const restriction)
        (DefinableFunction.projection 1) (DefinableFunction.projection 0)
    have bounded : (ℒₛₑₜ).Definable (fun v : Fin 3 → P => v 0 ∈ lower) :=
      DefinableRel.comp (P := Membership.mem) (DefinableFunction.const lower) (DefinableFunction.projection 0)
    have member : (ℒₛₑₜ).Definable (fun v : Fin 3 → P => v 0 ∈ v 2) :=
      DefinableRel.comp (P := Membership.mem) (DefinableFunction.projection 2) (DefinableFunction.projection 0)
    have inside : (ℒₛₑₜ).Definable (fun v : Fin 2 → P => v 1 ∈ C) :=
      DefinableRel.comp (P := Membership.mem) (DefinableFunction.const C) (DefinableFunction.projection 1)
    exact inside.and (Definable.all (bounded.imp (member.biconditional reads)))
  have read (a y : ConstructiblePoint X) (ha : a ∈ C) : R a y ↔ y.val = (j ⟨a.val, ha⟩).val := by
    let input : Domain E X := ⟨a.val, ha⟩
    let q : ConstructiblePoint X := ⟨(j input).val, class_mem C.property (j input).property⟩
    have image (d : ConstructiblePoint X) (hd : d ∈ lower) :
        ∃ z : ConstructiblePoint X,
          At (fun x y : ConstructiblePoint X => x ∈ y) restriction (a ∩ d) z ∧
          z.val = q.val ∩ (j ⟨d.val, subset _ hd⟩).val := by
      have intersect : a.val ∩ d.val ∈ W := by
        have atLower : d.val ∈ W := hd
        obtain ⟨β, hβ, bound⟩ := (mem_cumulativeLevel γ).mp (rank ▸ atLower)
        exact rank.symm ▸ (mem_cumulativeLevel γ).mpr
          ⟨β, hβ, fun x hx => bound x (mem_inter_iff.mp hx).2⟩
      let dp : Domain E X := ⟨d.val, subset _ hd⟩
      let p : Domain E X := ⟨a.val ∩ d.val, subset _ intersect⟩
      let z : ConstructiblePoint X := ⟨(j p).val, class_mem C.property (j p).property⟩
      have atH := (reads.at_iff p (j p).val).mpr rfl
      have map := (entries p.val p.property (j p).val).mp atH
      refine ⟨z, (class_at_iff restriction (a ∩ d) z).mpr ?_, ?_⟩
      · rw [TransitiveClass.inter_val]
        exact (w.codedRestriction.2 _ intersect _).mpr map
      · exact RelativeSetOperations.preserves_inter XT elementary (out := p) (A := input) (B := dp) rfl
    have truth (b : ConstructiblePoint X) (hb : b ∈ lower) : b ∈ q ↔
        ∃ d ∈ lower, ∃ z, At (fun x y : ConstructiblePoint X => x ∈ y) restriction (a ∩ d) z ∧ b ∈ z := by
      constructor
      · intro here
        obtain ⟨d, inW, c, atC, inC⟩ := covered b.val hb
        let d' : ConstructiblePoint X := ⟨d, class_mem lower.property inW⟩
        obtain ⟨z, edge, shape⟩ := image d' inW
        have atJ := (entries d (subset _ inW) c).mpr ((w.codedRestriction.2 d inW c).mp atC)
        have value := (reads.at_iff ⟨d, subset _ inW⟩ c).mp atJ
        have found : b.val ∈ z.val := shape.symm ▸
          mem_inter_iff.mpr ⟨show b.val ∈ q.val from here, value.symm ▸ inC⟩
        exact ⟨d', inW, z, edge, found⟩
      · rintro ⟨d, hd, z, edge, found⟩
        obtain ⟨a', another, shape⟩ := image d hd
        have dIn : (a ∩ d).val ∈ W := by
          have lift := (class_at_iff restriction (a ∩ d) z).mp edge
          exact (mem_of_mem_functions w.restriction.1 ((at_iff_mem_kpair _ _ _).mp lift)).1
        have mapUnique := w.restriction.map_unique dIn
        have mapped (v : ConstructiblePoint X) (atV : At (fun x y : ConstructiblePoint X => x ∈ y) restriction (a ∩ d) v) :=
          (w.codedRestriction.2 _ dIn _).mp ((class_at_iff restriction (a ∩ d) v).mp atV)
        have same := mapUnique.unique (mapped z edge) (mapped a' another)
        have part : b.val ∈ a'.val := same ▸ (show b.val ∈ z.val from found)
        have joint : b.val ∈ q.val ∩ (j ⟨d.val, subset _ hd⟩).val := shape ▸ part
        exact (mem_inter_iff.mp joint).1
    constructor
    · rintro ⟨inC, equation⟩
      apply mem_ext_iff.mpr
      intro b
      have agree (hb : b ∈ W) : b ∈ y.val ↔ b ∈ q.val :=
        let point : ConstructiblePoint X := ⟨b, class_mem lower.property hb⟩
        (equation point hb).trans (truth point hb).symm
      have ySub : y.val ⊆ W := mem_power_iff.mp (carrier ▸ (show y.val ∈ X from inC))
      have qSub : q.val ⊆ W := mem_power_iff.mp (carrier ▸ (j input).property)
      exact ⟨fun hy => (agree (ySub b hy)).mp hy, fun hq => (agree (qSub b hq)).mpr hq⟩
    · intro same
      have eq : y = q := Subtype.ext same
      exact eq.symm ▸ ⟨(j input).property, truth⟩
  have total (a : ConstructiblePoint X) (ha : a ∈ C) : ∃! y, R a y :=
    ⟨⟨(j ⟨a.val, ha⟩).val, class_mem C.property (j ⟨a.val, ha⟩).property⟩,
      (read a _ ha).mpr rfl, fun y hy => Subtype.ext ((read a y ha).mp hy)⟩
  obtain ⟨g, fn, hit⟩ := OpenTuring.SetTheory.Graphs.relation_graph_exists C C R defined total (fun _ _ _ hy => hy.1)
  refine ⟨g.val, g.property, ⟨(class_function_iff g C C).mp fn, ?_⟩, ?_⟩
  · intro a ha y
    let input : ConstructiblePoint X := ⟨a, class_mem C.property ha⟩
    have output (y : V) (mapped : MapAt X U a y) : y ∈ X := by
      have value := (reads.at_iff ⟨a, ha⟩ y).mp ((entries a ha y).mpr mapped)
      exact value ▸ (j ⟨a, ha⟩).property
    have translate (v : ConstructiblePoint X) :
        At E g.val a v.val ↔ MapAt X U a v.val := by
      have value : v.val = (j ⟨a, ha⟩).val ↔ MapAt X U a v.val :=
        eq_comm.trans ((reads.at_iff ⟨a, ha⟩ v.val).symm.trans (entries a ha v.val))
      exact ((class_at_iff g input v).symm.trans (at_iff_mem_kpair g input v)).trans
        ((hit input ha v).trans ((read input v ha).trans value))
    constructor
    · intro edge
      have yIn := (mem_of_mem_functions ((class_function_iff g C C).mp fn) ((at_iff_mem_kpair _ _ _).mp edge)).2
      exact (translate ⟨y, class_mem C.property yIn⟩).mp edge
    · intro mapped
      exact (translate ⟨y, class_mem C.property (output y mapped)⟩).mpr mapped
  · intro a ha
    let y := carrierLift lower restriction a
    have within : y ⊆ lower := fun b hb => (mem_carrierLift.mp hb).1
    have sub : y.val ⊆ W := (TransitiveClass.subset_iff y lower).mp within
    have inside : y ∈ C :=
      Eq.mpr (congrArg (fun Z : V => y.val ∈ Z) carrier) (mem_power_iff.mpr sub)
    have accepts : R a y :=
      ⟨inside, fun b hb => mem_carrierLift.trans (and_iff_right hb)⟩
    have observed : y.val = (j ⟨a.val, ha⟩).val := (read a y ha).mp accepts
    have mapped : MapAt X U a.val (j ⟨a.val, ha⟩).val :=
      (entries a.val ha _).mp ((reads.at_iff ⟨a.val, ha⟩ _).mpr rfl)
    have correct : w.classMap a = y := Subtype.ext ((w.classMap_value a _ mapped).trans observed.symm)
    have lowerName : lower = ⋃ˢ C := Subtype.ext w.lowerPoint_val.symm
    simpa only [y, lowerName] using correct

theorem Witness.carrier_graph_constructible {height κ W X U graph : V} (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    ∃ g, RelativeConstructible X g ∧ Restricts X U X X g := by
  letI := class_zf X
  obtain ⟨g, known, map, _⟩ := w.carrier_graph_and_lift closed
  exact ⟨g, known, map⟩

theorem Witness.carrier_lift_value {height κ W X U graph : V} (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    let C := basePoint X
    ∀ a ∈ C, w.classMap a = carrierLift (⋃ˢ C) (⟨graph, w.proper⟩ : ConstructiblePoint X) a := by
  letI := class_zf X
  obtain ⟨_, _, _, computes⟩ := w.carrier_graph_and_lift closed
  exact computes

/-- The restriction to the carrier is computed by a set operation
on the lower graph, uniformly in the proper witness. -/
theorem Witness.canonical_carrier_graph {height κ W X U graph : V} (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    letI := class_zf X
    let C := basePoint X
    Restricts X U X X (carrierGraph (⋃ˢ C) C (⟨graph, w.proper⟩ : ConstructiblePoint X)).val := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let lower := ⋃ˢ C
  let seed : Point := ⟨graph, w.proper⟩
  let g := carrierGraph lower C seed
  have inside (a : Point) (ha : a ∈ C) : carrierLift lower seed a ∈ C := by
    have member := w.classMap_elementary (.mem 0 1 : OpenTuring.FirstOrder.MembershipFragment.Formula 2) (![a, C] : Fin 2 → Point)
    change a ∈ C ↔ w.classMap a ∈ w.classMap C at member
    rw [w.classMap_carrier, w.carrier_lift_value closed a ha] at member
    exact member.mp ha
  have fn : g ∈ C ^ C :=
    OpenTuring.SetTheory.Graphs.parameterGraph_function (carrierLift lower) (carrierLift_definable lower) C C seed inside
  have reads (a y : Point) : (⟨a, y⟩ₖ : Point) ∈ g ↔ a ∈ C ∧ y = carrierLift lower seed a :=
    OpenTuring.SetTheory.Graphs.parameterGraph_apply (carrierLift lower) (carrierLift_definable lower) C seed a y
  refine ⟨(class_function_iff g C C).mp fn, fun a ha y => ?_⟩
  let x : Point := ⟨a, class_mem C.property ha⟩
  have xIn : x ∈ C := ha
  have lift := w.carrier_lift_value closed x xIn
  have actual : At E g.val a (w.classMap x).val :=
    (class_at_iff g x (w.classMap x)).mp ((at_iff_mem_kpair _ _ _).mpr ((reads x _).mpr ⟨xIn, lift⟩))
  constructor
  · intro edge
    let b : Point := ⟨y, graph_value_in_class g edge⟩
    have agrees := ((reads x b).mp ((at_iff_mem_kpair _ _ _).mp ((class_at_iff g x b).mpr edge))).2
    have name : (w.classMap x).val = y := congrArg Subtype.val (lift.trans agrees.symm)
    exact name ▸ w.classMap_at x
  · intro mapped
    exact w.classMap_value x y mapped ▸ actual

set_option maxHeartbeats 400000 in
/-- The proper map has a restriction in the constructible class on
any set the class can enumerate from the carrier. -/
theorem Witness.covered_restriction {height κ W X U graph A p : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (present : RelativeConstructible X p) (cover : p ∈ A ^ X) (onto : range p = A) :
    ∃ B g, RelativeConstructible X g ∧ Restricts X U A B g := by
  obtain ⟨c, cIn, carrierMap⟩ := w.carrier_graph_constructible closed
  letI := class_zf X
  let C := basePoint X
  let chart : ConstructiblePoint X := ⟨p, present⟩
  let carrier : ConstructiblePoint X := ⟨c, cIn⟩
  let image := w.classMap chart
  let q := image.val
  let domain := range chart
  let target := range image
  have domainVal : domain.val = A := (class_range_val chart).trans onto
  have innerFunction : chart ∈ domain ^ C := (class_function_iff chart C domain).mpr (domainVal.symm ▸ cover)
  have imageFunction := (class_function_iff image (w.classMap C) (w.classMap domain)).mp
    (w.classMap_function innerFunction)
  have single (i a b : V) (first : At E q i a) (second : At E q i b) : a = b := by
    letI := IsFunction.of_mem imageFunction
    exact IsFunction.unique ((at_iff_mem_kpair _ _ _).mp first) ((at_iff_mem_kpair _ _ _).mp second)
  have sends (t a u b : V) (entry : At E p t a) (atT : MapAt X U t u) (atA : MapAt X U a b) :
      At E q u b := by
    obtain ⟨hasT, hasA⟩ := graph_components_in_class present ((at_iff_mem_kpair _ _ _).mp entry)
    let t' : ConstructiblePoint X := ⟨t, hasT⟩
    let a' : ConstructiblePoint X := ⟨a, hasA⟩
    have sent := (class_at_iff image (w.classMap t') (w.classMap a')).mp
      (w.classMap_graph ((class_at_iff chart t' a').mpr entry))
    rwa [w.classMap_value t' u atT, w.classMap_value a' b atA] at sent
  let read (a b : ConstructiblePoint X) := ∃ t u : ConstructiblePoint X,
    At (fun x y => x ∈ y) chart t a ∧ At (fun x y => x ∈ y) carrier t u ∧ At (fun x y => x ∈ y) image u b
  have defined : ℒₛₑₜ-relation read := by
    let P := ConstructiblePoint X
    let Rel (x y : P) := x ∈ y
    letI : ℒₛₑₜ-relation₃ (At Rel) := At_definable (V := P)
    have first : (ℒₛₑₜ).Definable (fun v : Fin 4 → P => At Rel chart (v 1) (v 2)) :=
      DefinableRel₃.comp (P := At Rel) (DefinableFunction.const chart)
        (DefinableFunction.projection 1) (DefinableFunction.projection 2)
    have second : (ℒₛₑₜ).Definable (fun v : Fin 4 → P => At Rel carrier (v 1) (v 0)) :=
      DefinableRel₃.comp (P := At Rel) (DefinableFunction.const carrier)
        (DefinableFunction.projection 1) (DefinableFunction.projection 0)
    have third : (ℒₛₑₜ).Definable (fun v : Fin 4 → P => At Rel image (v 0) (v 3)) :=
      DefinableRel₃.comp (P := At Rel) (DefinableFunction.const image)
        (DefinableFunction.projection 0) (DefinableFunction.projection 3)
    exact Definable.exs (Definable.exs (first.and (second.and third)))
  have read_sound {a b : ConstructiblePoint X} (found : read a b) : MapAt X U a.val b.val := by
    obtain ⟨t, u, original, lifted, value⟩ := found
    have fromChart := (class_at_iff chart t a).mp original
    have inX := (mem_of_mem_functions cover ((at_iff_mem_kpair p t.val a.val).mp fromChart)).1
    have atT := (carrierMap.2 t.val inX u.val).mp ((class_at_iff carrier t u).mp lifted)
    obtain ⟨v, ⟨_, atV⟩, _⟩ := w.class_image a.property
    have same := single u.val b.val v ((class_at_iff image u b).mp value)
      (sends t.val a.val u.val v fromChart atT atV)
    exact same.symm ▸ atV
  have read_complete {a : ConstructiblePoint X} {b : V} (inside : a ∈ domain)
      (maps : MapAt X U a.val b) : ∃ hb : RelativeConstructible X b, read a ⟨b, hb⟩ := by
    have inRange : a.val ∈ range p := (class_range_val chart) ▸
      (show a.val ∈ (range chart).val from inside)
    obtain ⟨t, entry⟩ := mem_range_iff.mp inRange
    have inX := (mem_of_mem_functions cover entry).1
    obtain ⟨u, uIn, carrierEntry⟩ := exists_of_mem_function carrierMap.1 t inX
    have selected := sends t a.val u b ((at_iff_mem_kpair p t a.val).mpr entry)
      ((carrierMap.map_iff inX).mpr carrierEntry) maps
    let t' : ConstructiblePoint X := ⟨t, class_mem (base_in_class X) inX⟩
    let u' : ConstructiblePoint X := ⟨u, class_mem (base_in_class X) uIn⟩
    refine ⟨graph_value_in_class image selected, t', u', ?_, ?_, ?_⟩
    · exact (class_at_iff chart t' a).mpr ((at_iff_mem_kpair p t a.val).mpr entry)
    · exact (class_at_iff carrier t' u').mpr ((at_iff_mem_kpair c t u).mpr carrierEntry)
    · exact (class_at_iff image u' _).mpr selected
  have total (a : ConstructiblePoint X) (inside : a ∈ domain) : ∃! b, read a b := by
    obtain ⟨v, ⟨known, maps⟩, unique⟩ := w.class_image a.property
    obtain ⟨hv, found⟩ := read_complete inside maps
    exact ⟨⟨v, hv⟩, found, fun y hy => Subtype.ext (unique y.val ⟨y.property, read_sound hy⟩)⟩
  have bounded (a : ConstructiblePoint X) (_ : a ∈ domain) (b : ConstructiblePoint X) (edge : read a b) :
      b ∈ target := by
    obtain ⟨_, u, _, _, value⟩ := edge
    exact mem_range_of_kpair_mem ((at_iff_mem_kpair image u b).mp value)
  obtain ⟨g, fn, reads⟩ := OpenTuring.SetTheory.Graphs.relation_graph_exists domain target read defined total bounded
  have function : g.val ∈ target.val ^ A := domainVal ▸ (class_function_iff g domain target).mp fn
  refine ⟨target.val, g.val, g.property, function, fun x hx y => ?_⟩
  have member : x ∈ domain.val := domainVal.symm ▸ hx
  let a : ConstructiblePoint X := ⟨x, class_mem domain.property member⟩
  have translated (b : ConstructiblePoint X) :
      At E g.val x b.val ↔ read a b :=
    ((class_at_iff g a b).symm.trans (at_iff_mem_kpair g a b)).trans (reads a member b)
  constructor
  · intro edge
    let b : ConstructiblePoint X := ⟨y, graph_value_in_class g edge⟩
    have found : read a b := (translated b).mp edge
    exact read_sound (a := a) (b := b) found
  · intro mapped
    obtain ⟨hy, found⟩ := read_complete (a := a) member mapped
    exact (translated ⟨y, hy⟩).mpr found

/-- The definable proper-ultrapower map has a set graph on any set of
constructible points. In particular this gives its ordinal restrictions. -/
theorem Witness.set_restriction {height κ lower X U graph A : V}
    (w : Witness height κ lower X U graph) (inside : ∀ x ∈ A, RelativeConstructible X x) :
    ∃ B g, Restricts X U A B g := by
  have total (x : V) (hx : x ∈ A) : ∃! y, MapAt X U x y := by
    obtain ⟨a, ordinal, present⟩ := inside x hx
    obtain ⟨b, g, bOrdinal, _, _, graph, _⟩ := (stage_graphs X U).mp w.stages a ordinal
    exact graph.map_unique present
  have defined := map_at_definable X U
  obtain ⟨B, image⟩ := replacement_rel_exists_of_mem_existsUnique A (MapAt X U) total defined
  obtain ⟨g, function, records⟩ := OpenTuring.SetTheory.Graphs.relation_graph_exists A B (MapAt X U)
    defined total (fun x hx y hy => (image y).mpr ⟨x, hx, hy⟩)
  exact ⟨B, g, function, fun x hx y => (at_iff_mem_kpair g x y).trans (records x hx y)⟩

end OpenTuring.Theory.I0.Iteration
