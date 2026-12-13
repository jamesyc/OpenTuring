module
public import OpenTuring.SetTheory.Collapse.Mostowski
public import OpenTuring.Theory.I0.Iteration.Rank.RankCarrierMap
public import OpenTuring.Theory.I0.Iteration.Ultrapower.UltrapowerTransitive

public section

open OpenTuring.SetTheory.Classes (base_in_class class_mem)

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary restrictedGraph at_iff_mem_kpair)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.RelativeHierarchy OpenTuring.SetTheory.RankStage OpenTuring.SetTheory.Collapse
open OpenTuring.SetTheory.Graphs (relation_graph_exists)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

private theorem identity_collapse (X : V) (transitive : IsTransitive X) : MostowskiCollapse X E X (identity X) := by
  refine ⟨transitive, identity_mem_function X, ?_, fun a b x y first second => ?_⟩
  · apply mem_ext_iff.mpr
    intro y
    constructor
    · intro hy
      obtain ⟨a, edge⟩ := mem_range_iff.mp hy
      obtain ⟨ha, rfl⟩ := kpair_mem_identity_iff.mp edge
      exact ha
    · exact fun hy => mem_range_of_kpair_mem (kpair_mem_identity_iff.mpr ⟨hy, rfl⟩)
  · obtain ⟨_, rfl⟩ := kpair_mem_identity_iff.mp first
    obtain ⟨_, rfl⟩ := kpair_mem_identity_iff.mp second
    exact ⟨Iff.rfl, Iff.rfl⟩

attribute [local irreducible] MapAt

set_option maxHeartbeats 800000 in
/-- The rank-derived ultrapower fixes the carrier. Its members are the
preimage representatives, whose comparison induces a collapse onto the
original carrier inside the ambient model. -/
theorem rank_collapse_fixes_carrier (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ) {code : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (moved : ∃ x ∈ cumulativeLevel (γ.succ.succ : V), ¬At E code x x)
    [(ConstructiblePoint (cumulativeLevel (γ.succ : V)))↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    let X := cumulativeLevel (γ.succ : V)
    let U := derivedMeasure X code (restrictedGraph code (cumulativeLevel (γ : V)))
    ExistentialWitnesses (X := X) U → (∀ f, Admissible X f → ∃ y, ValueAt X U f y) →
    MapAt X U X X ∧ ∀ a : ConstructiblePoint X, a.val ∈ X →
      ValueAt X U (preimageRepresentative (rankLowerPoint γ) a).graph.val a.val := by
  let X := cumulativeLevel (γ.succ : V)
  let W := rankLowerPoint γ
  let U := derivedMeasure X code (restrictedGraph code (cumulativeLevel (γ : V)))
  dsimp only
  intro witnesses values
  have filter : UltrafilterOn X U := (ultrafilter_eval X U).mp (ultrafilter_from_rank_embedding γ closed coded)
  let C := basePoint X
  let constant := Representative.constant C
  have core : Admissible X constant.graph.val := (representative_eval _ _).mpr ⟨constant, rfl⟩
  obtain ⟨Y, constantValue⟩ := values constant.graph.val core
  have maps : MapAt X U X Y := (embedding_at_eval C Y).mpr constantValue
  have source : IsTransitive X := OpenTuring.SetTheory.Rank.level_transitive γ.succ
  have target : IsTransitive Y := map_preserves_transitivity filter witnesses values (x := C) source maps
  let P (a y : V) := ∃ f, IsPreimageGraph X W.val a f ∧ ValueAt X U f y
  have defined : ℒₛₑₜ-relation[V] P := by
    have graph := isPreimageGraph_definable X W.val
    have collapse := valueAt_definable X U
    unfold P
    definability
  have read (a : ConstructiblePoint X) (y : V) : P a.val y ↔ ValueAt X U (preimageRepresentative W a).graph.val y := by
    constructor
    · rintro ⟨f, fn, atY⟩
      exact ((preimageGraph_spec W a).mp fn) ▸ atY
    · exact fun atY => ⟨_, (preimageGraph_spec W a).mpr rfl, atY⟩
  have total (a : V) (ha : a ∈ X) : ∃! y, P a y := by
    let p : ConstructiblePoint X := ⟨a, class_mem (base_in_class X) ha⟩
    let f := preimageRepresentative W p
    obtain ⟨y, atY⟩ := values f.graph.val ((representative_eval _ _).mpr ⟨f, rfl⟩)
    exact ⟨y, (read p y).mpr atY, fun z atZ => ultrapower_value_unique filter ((read p z).mp atZ) atY⟩
  have bounded (a : V) (ha : a ∈ X) (y : V) (atY : P a y) : y ∈ Y := by
    let p : ConstructiblePoint X := ⟨a, class_mem (base_in_class X) ha⟩
    apply (represented_values_compare filter witnesses ((read p y).mp atY) constantValue).2.mpr
    refine ⟨X, filter.1, fun t ht => ?_⟩
    change ((preimageRepresentative W p).value t).val ∈ (constant.value t).val
    rw [preimageRepresentative_value W p t ht, Representative.constant_value C t ht]
    change boundedPreimage (cumulativeLevel (γ : V)) t.val a ∈ cumulativeLevel (γ.succ : V)
    rw [OpenTuring.SetTheory.Rank.level_succ γ, mem_power_iff]
    exact fun _ h => (mem_boundedPreimage_at.mp h).1
  obtain ⟨g, function, entry⟩ := OpenTuring.SetTheory.Graphs.relation_graph_exists X Y P defined total bounded
  have reflectsMem {a b y z : V} (ay : (⟨a, y⟩ₖ : V) ∈ g) (bz : (⟨b, z⟩ₖ : V) ∈ g) :
      a ∈ b ↔ y ∈ z := by
    have ha := (mem_of_mem_functions function ay).1
    have hb := (mem_of_mem_functions function bz).1
    let p : ConstructiblePoint X := ⟨a, class_mem (base_in_class X) ha⟩
    let q : ConstructiblePoint X := ⟨b, class_mem (base_in_class X) hb⟩
    have yAt := (read p y).mp ((entry a ha y).mp ay)
    have zAt := (read q z).mp ((entry b hb z).mp bz)
    exact (preimage_modulo_member γ closed coded p q ha hb).symm.trans (represented_values_compare filter witnesses yAt zAt).2.symm
  have onto : range g = Y := by
    apply mem_ext_iff.mpr
    intro y
    constructor
    · intro included
      obtain ⟨a, ay⟩ := mem_range_iff.mp included
      exact (mem_of_mem_functions function ay).2
    · intro hy
      obtain ⟨f, admissible, atY⟩ := collapse_point_mem ⟨_, core, constantValue⟩ hy
      obtain ⟨rep, rfl⟩ := (representative_eval _ _).mp admissible
      have large := (represented_values_compare filter witnesses atY constantValue).2.mp hy
      have conditions : Large U (fun t : ConstructiblePoint X => ∃ z : ConstructiblePoint X,
          z.val ∈ X ∧ (⟨t, z⟩ₖ : ConstructiblePoint X) ∈ rep.graph) := by
        obtain ⟨A, measured, known⟩ := large
        refine ⟨A, measured, fun t inA => ?_⟩
        have ht := (filter.2.1 A measured).1 t.val inA
        have atCarrier : constant.value t = C := Representative.constant_value C t ht
        have member : (rep.value t).val ∈ (constant.value t).val := known t inA
        have inside : (rep.value t).val ∈ X := by
          change (rep.value t).val ∈ C.val
          simpa only [atCarrier] using member
        have atZ := (rep.value_at t (rep.value t) ht).mp rfl
        have classAt := (class_at_iff rep.graph _ _).mpr atZ
        exact ⟨rep.value t, inside, (at_iff_mem_kpair _ _ _).mp classAt⟩
      obtain ⟨b, hb, selected⟩ := rank_preimage_on_large γ closed coded moved rep.graph conditions
      let f := preimageRepresentative W b
      have same : EqualModulo U rep f := by
        obtain ⟨A, measured, agreement⟩ := selected
        refine ⟨A, measured, fun t h => ?_⟩
        have ht := (filter.2.1 A measured).1 t.val h
        exact ((rep.value_at t (f.value t) ht).mpr
          ((class_at_iff rep.graph _ _).mp ((at_iff_mem_kpair _ _ _).mpr (agreement t h)))).symm
      have eligible : Admissible X f.graph.val := (representative_eval _ _).mpr ⟨f, rfl⟩
      obtain ⟨z, atZ⟩ := values f.graph.val eligible
      have eq := (represented_values_compare filter witnesses atY atZ).1.mpr same
      exact mem_range_of_kpair_mem ((entry b.val hb y).mpr ((read b y).mpr (eq.symm ▸ atZ)))
  have collapse : MostowskiCollapse X E Y g := by
    refine ⟨target, function, onto, fun a b y z ay bz => ⟨?_, reflectsMem ay bz⟩⟩
    have ha := (mem_of_mem_functions function ay).1
    have hb := (mem_of_mem_functions function bz).1
    constructor
    · rintro rfl
      exact (exists_unique_of_mem_function function a ha).unique ay bz
    · intro same
      apply mem_ext_iff.mpr
      intro t
      have preserves (ht : t ∈ X) : t ∈ a ↔ t ∈ b := by
        obtain ⟨v, _, tv⟩ := exists_of_mem_function function t ht
        exact (reflectsMem tv ay).trans (same.symm ▸ (reflectsMem tv bz).symm)
      exact ⟨fun ht => (preserves (source.transitive a ha t ht)).mp ht,
        fun ht => (preserves (source.transitive b hb t ht)).mpr ht⟩
  have identity := identity_collapse X source
  obtain ⟨graphs, equal⟩ := MostowskiCollapse.unique identity.source_wellFounded collapse identity
  have fixed : MapAt X U X X := equal ▸ maps
  refine ⟨fixed, fun a ha => ?_⟩
  have atA : (⟨a.val, a.val⟩ₖ : V) ∈ g := graphs.symm ▸ kpair_mem_identity_iff.mpr ⟨ha, rfl⟩
  exact (read a a.val).mp ((entry a.val ha a.val).mp atA)

/-- On members of the carrier, the collapse map agrees with the rank graph. -/
theorem rank_collapse_carrier_map (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ) {code : V}
    (coded : CodedElementary (cumulativeLevel (γ.succ.succ : V)) code)
    (moved : ∃ x ∈ cumulativeLevel (γ.succ.succ : V), ¬At E code x x)
    [(ConstructiblePoint (cumulativeLevel (γ.succ : V)))↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    let X := cumulativeLevel (γ.succ : V)
    let U := derivedMeasure X code (restrictedGraph code (cumulativeLevel (γ : V)))
    ExistentialWitnesses (X := X) U → (∀ f, Admissible X f → ∃ y, ValueAt X U f y) →
    ∀ x ∈ X, ∀ y, MapAt X U x y ↔ At E code x y := by
  let X := cumulativeLevel (γ.succ : V)
  let U := derivedMeasure X code (restrictedGraph code (cumulativeLevel (γ : V)))
  dsimp only
  intro witnesses values x hx y
  have filter : UltrafilterOn X U := (ultrafilter_eval X U).mp (ultrafilter_from_rank_embedding γ closed coded)
  obtain ⟨b, hb, rankValue⟩ := rank_carrier_graph γ coded hx
  let p : ConstructiblePoint X := ⟨x, class_mem (base_in_class X) hx⟩
  let q : ConstructiblePoint X := ⟨b, class_mem (base_in_class X) hb⟩
  let f := Representative.constant p
  have admissible : Admissible X f.graph.val := (representative_eval _ _).mpr ⟨f, rfl⟩
  obtain ⟨z, atZ⟩ := values f.graph.val admissible
  have atB := (rank_collapse_fixes_carrier γ closed coded moved witnesses values).2 q hb
  have equivalent := preimage_modulo_constant γ closed coded p q hx hb ((rankValue b).mpr rfl)
  have zb := (represented_values_compare filter witnesses atZ atB).1.mpr equivalent
  have eq : z = b := zb
  have image : ValueAt X U f.graph.val b := eq ▸ atZ
  have unique : ValueAt X U f.graph.val y ↔ y = b :=
    ⟨fun atY => ultrapower_value_unique filter atY image, fun eq => eq.symm ▸ image⟩
  exact (embedding_at_eval p y).trans (unique.trans (rankValue y).symm)

end OpenTuring.Theory.I0.Iteration
