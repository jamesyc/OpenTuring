module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassRestrictions
public import OpenTuring.SetTheory.Choice.CodedOrdinalCover

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible base_in_class class_mem relativeConstructible_defines)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint TransitiveClass)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (At_definable at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs (atDef)

open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

/-- Evaluate the next map using the image of a restriction whose
domain is enumerated by the original carrier. -/
@[expose] def NextMapAt (X U a b : V) : Prop :=
  ∃ p g T D q, RelativeConstructible X p ∧ p ∈ range p ^ X ∧
    RelativeConstructible X g ∧ Restricts X U (range p) T g ∧
    MapAt X U (range p) D ∧ MapAt X U g q ∧ a ∈ D ∧ At E q a b

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem mapAt_definable_with_measure (X : V) : ℒₛₑₜ-relation₃[V] (MapAt X) := by
  let args : Fin 4 → SetTheorySemiterm V 3 := ![&X, #0, #1, #2]
  refine ⟨(Rew.embSubsts args) ▹ OpenTuring.Theory.I0.ultrapowerEmbeddingDef, fun v => ?_⟩
  change ((Rew.embSubsts args) ▹ OpenTuring.Theory.I0.ultrapowerEmbeddingDef).Eval v id ↔ MapAt X (v 0) (v 1) (v 2)
  rw [Semiformula.eval_embSubsts]
  have values : Semiterm.val v id ∘ args = ![X, v 0, v 1, v 2] := by
    simp [args, Matrix.comp_vecCons', Matrix.vec_single_eq_const, Function.comp_def]
  simpa only [values, MapAt]

private theorem restricts_definable_with_measure (X : V) : ℒₛₑₜ-relation₄[V] (Restricts X) := by
  let args : Fin 5 → SetTheorySemiterm V 4 := ![&X, #0, #1, #2, #3]
  refine ⟨(Rew.embSubsts args) ▹ OpenTuring.Theory.I0.ultrapowerRestrictionDef, fun v => ?_⟩
  rw [Semiformula.eval_embSubsts]
  have values : Semiterm.val v id ∘ args = ![X, v 0, v 1, v 2, v 3] := by
    simp [args, Matrix.comp_vecCons', Matrix.vec_single_eq_const, Function.comp_def]
  rw [values]
  exact restriction_eval X (v 0) (v 1) (v 2) (v 3)

theorem nextMapAt_definable_with_measure (X : V) : ℒₛₑₜ-relation₃[V] (NextMapAt X) := by
  have restriction := restricts_definable_with_measure X
  have classPred := (relativeConstructible_defines (V := V)).to_definable
  have mapped := mapAt_definable_with_measure X
  have reads := At_definable (V := V)
  unfold NextMapAt
  definability

theorem nextMapAt_definable (X U : V) : ℒₛₑₜ-relation[V] (NextMapAt X U) := by
  letI := nextMapAt_definable_with_measure X
  exact DefinableRel₃.comp (P := NextMapAt X) (DefinableFunction.const U)
    (DefinableFunction.projection 0) (DefinableFunction.projection 1)

attribute [local irreducible] MapAt

section Class

variable {height κ W X U graph : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => ConstructiblePoint X
local notation "C" => basePoint X
local notation "Rel" => (fun (a b : Point) => a ∈ b)

private theorem Witness.image_restriction_function (w : Witness height κ W X U graph)
    {D g : Point} {T : V} (before : Restricts X U D.val T g.val) :
    w.classMap g ∈ w.classMap (range g) ^ w.classMap D := by
  apply w.classMap_function
  apply (class_function_iff g D (range g)).mpr
  rw [class_range_val g]
  exact mem_function_range_of_mem_function before.1

theorem Witness.next_on_chart (w : Witness height κ W X U graph)
    {p g a b : Point} {T : V} (fn : p ∈ range p ^ C)
    (original : Restricts X U (range p).val T g.val)
    (inside : a ∈ w.classMap (range p)) (reads : At Rel (w.classMap g) a b) :
    NextMapAt X U a.val b.val := by
  let D := range p
  have span : D.val = range p.val := class_range_val p
  have outer := (class_function_iff p C D).mp fn
  exact ⟨p.val, g.val, T, (w.classMap D).val, (w.classMap g).val,
    p.property, span ▸ outer, g.property, span ▸ original, span ▸ w.classMap_at D,
    w.classMap_at g, inside, (class_at_iff (w.classMap g) a b).mp reads⟩

/-- The proper seed witnesses membership in the image of some
constructible carrier-enumerated set for every point of the class. -/
theorem Witness.in_image_of_carrier_chart (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) (a : Point) :
    ∃ f : Representative X, a ∈ w.classMap (range f.graph) := by
  obtain ⟨f, atA⟩ := w.proper_seed_generates closed a
  have imageFn := w.classMap_function f.class_function
  exact ⟨f, (mem_of_mem_functions imageFn ((at_iff_mem_kpair _ _ _).mp atA)).2⟩

private def tupleValuesDef : SetTheorySemisentence 4 :=
  “g A N p. ∀ t ∈ A, ∀ i ∈ N, ∃ x u v,
    !kpair.dfn x t i ∧ !value.dfn u p t ∧ !znth.dfn v u i ∧ !atDef g x v”

private theorem tupleValues_defines :
    Defined (fun v : Fin 4 → Point => ∀ t ∈ v 1, ∀ i ∈ v 2,
      At Rel (v 0) (⟨t, i⟩ₖ : Point) (znth (value (v 3) t) i)) tupleValuesDef :=
  .mk fun v => by simp [tupleValuesDef, OpenTuring.SetTheory.Coding.SetAssignments.at_defines.iff, kpair.defined.iff,
    znth.defined.iff, value.defined.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- One image domain contains every entry of an internally finite
tuple. Encode all coordinates using the carrier and its natural numbers. -/
theorem Witness.tuple_range_in_image_chart (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) {a square : Point}
    (sequence : Seq a) (finite : lh a ∈ (ω : Point)) (naturals : (ω : Point) ⊆ C)
    (squareFn : square ∈ (C ×ˢ C) ^ C) (squareOnto : range square = C ×ˢ C) :
    ∃ f : Representative X, range a ⊆ w.classMap (range f.graph) := by
  obtain ⟨p, edge⟩ := w.proper_seed_generates closed a
  let N : Point := ω
  let s : Point := ⟨graph, w.proper⟩
  have inSeed : s ∈ C := w.seed_mem_carrier closed
  have sub : C ×ˢ N ⊆ C ×ˢ C := by
    intro z hz
    obtain ⟨t, ht, i, hi, rfl⟩ := mem_prod_iff.mp hz
    exact mem_prod_iff.mpr ⟨t, ht, i, naturals _ hi, rfl⟩
  have base : (⟨(0 : Point), (0 : Point)⟩ₖ : Point) ∈ C ×ˢ N :=
    mem_prod_iff.mpr ⟨0, naturals _ zero_mem_ω, 0, zero_mem_ω, rfl⟩
  obtain ⟨r, rFn, rOnto⟩ := OpenTuring.SetTheory.Choice.subset_retraction sub ⟨_, base⟩
  let chart := compose square r
  have chartFn : chart ∈ (C ×ˢ N) ^ C := compose_function squareFn rFn
  have chartOnto : range chart = C ×ˢ N := OpenTuring.SetTheory.Choice.compose_onto rFn squareOnto rOnto
  let entryAt (z : Point) := znth (value p.graph (kpair.π₁ z)) (kpair.π₂ z)
  have defined : ℒₛₑₜ-function₁ entryAt := by unfold entryAt; definability
  let h := OpenTuring.SetTheory.Graphs.functionGraphOver (C ×ˢ N) entryAt defined
  have reads (z : Point) (hz : z ∈ C ×ˢ N) : (⟨z, entryAt z⟩ₖ : Point) ∈ h :=
    (OpenTuring.SetTheory.Graphs.functionGraphOver_apply _ _ _ z _).mpr ⟨hz, rfl⟩
  have hFn : h ∈ range h ^ (C ×ˢ N) :=
    OpenTuring.SetTheory.Graphs.functionGraphOver_function _ _ _ _ fun z hz => mem_range_of_kpair_mem (reads z hz)
  have spec (t : Point) (ht : t ∈ C) (i : Point) (hi : i ∈ N) :
      At Rel h (⟨t, i⟩ₖ : Point) (znth (value p.graph t) i) := by
    have hit := reads (⟨t, i⟩ₖ : Point) (mem_prod_iff.mpr ⟨t, ht, i, hi, rfl⟩)
    exact (at_iff_mem_kpair _ _ _).mpr (by simpa [entryAt] using hit)
  have mapped := (SetTheoryMap.relation w.classMap_elementary tupleValues_defines ![h, C, N, p.graph]).mp spec
  change ∀ t ∈ w.classMap C, ∀ i ∈ w.classMap N,
    At Rel (w.classMap h) (⟨t, i⟩ₖ : Point) (znth (value (w.classMap p.graph) t) i) at mapped
  have fixed : w.classMap N = N :=
    SetTheoryMap.preservesFunction w.classMap_elementary ω.defined (![] : Fin 0 → Point)
  rw [w.classMap_carrier, fixed] at mapped
  let q := compose chart h
  have qFn : q ∈ range h ^ C := compose_function chartFn hFn
  have rangeAt : range q = range h := OpenTuring.SetTheory.Choice.compose_onto hFn chartOnto rfl
  let f : Representative X :=
    ⟨q, mem_function_range_of_mem_function ((class_function_iff q C (range h)).mp qFn)⟩
  refine ⟨f, fun y hy => ?_⟩
  obtain ⟨i, atY⟩ := mem_range_iff.mp hy
  have iNat : i ∈ N := IsTransitive.ω.transitive _ finite _ (sequence.lt_lh_of_mem atY)
  letI := IsFunction.of_mem (w.classMap_function p.class_function)
  have valueAt : value (w.classMap p.graph) s = a :=
    OpenTuring.SetTheory.Graphs.value_of_entry ((at_iff_mem_kpair _ _ _).mp edge)
  have inGraph := mapped s inSeed i iNat
  rw [valueAt, sequence.znth_eq_of_mem atY] at inGraph
  have inImage := (mem_of_mem_functions (w.classMap_function hFn) ((at_iff_mem_kpair _ _ _).mp inGraph)).2
  change y ∈ w.classMap (range q)
  rwa [rangeAt]

theorem Witness.next_value_exists (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) (a : Point) :
    ∃ b : Point, NextMapAt X U a.val b.val := by
  obtain ⟨f, inside⟩ := w.in_image_of_carrier_chart closed a
  let D := range f.graph
  have span : D.val = range f.graph.val := class_range_val f.graph
  have fn : f.graph.val ∈ D.val ^ X := span.symm ▸ f.total
  obtain ⟨T, g, known, original⟩ := w.covered_restriction closed f.graph.property fn span.symm
  let h : Point := ⟨g, known⟩
  obtain ⟨b, _, entry⟩ := exists_of_mem_function (w.image_restriction_function (g := h) original) a inside
  exact ⟨b, w.next_on_chart f.class_function original inside ((at_iff_mem_kpair _ _ _).mpr entry)⟩

private theorem Witness.next_value_data (w : Witness height κ W X U graph) {a b : V} (atB : NextMapAt X U a b) :
    ∃ (p h : Point) (T : V), p ∈ range p ^ C ∧ Restricts X U (range p).val T h.val ∧
      a ∈ (w.classMap (range p)).val ∧ At E (w.classMap h).val a b := by
  obtain ⟨p, g, T, D, q, hp, fn, hg, original, atD, atQ, inside, reads⟩ := atB
  let c : Point := ⟨p, hp⟩
  let h : Point := ⟨g, hg⟩
  have span : (range c).val = range p := class_range_val c
  have rangeImage := w.classMap_value (range c) D (span.symm ▸ atD)
  have graphImage := w.classMap_value h q atQ
  exact ⟨c, h, T, (class_function_iff c C (range c)).mpr (span.symm ▸ fn), span.symm ▸ original,
    rangeImage.symm ▸ inside, graphImage.symm ▸ reads⟩

/-- The image restrictions agree on overlap. Pull the overlap back to
the intersection of the two original carrier-enumerated domains. -/
theorem Witness.next_value_unique (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) {a b c : V}
    (first : NextMapAt X U a b) (second : NextMapAt X U a c) : b = c := by
  obtain ⟨p, g, T, pFn, original, inP, atB⟩ := w.next_value_data first
  obtain ⟨q, h, T', qFn, another, inQ, atC⟩ := w.next_value_data second
  let D := range p
  let F := range q
  let J := D ∩ F
  let x : Point := ⟨a, class_mem (w.classMap D).property inP⟩
  have mapped := SetTheoryMap.preservesFunction w.classMap_elementary inter.defined ![D, F]
  change w.classMap J = w.classMap D ∩ w.classMap F at mapped
  have inJ : x ∈ w.classMap J := mapped.symm ▸ mem_inter_iff.mpr ⟨inP, inQ⟩
  have nonemptyDef : Defined (fun v : Fin 1 → Point => IsNonempty (v 0)) isNonempty :=
    .mk fun v => by simp [isNonempty, isNonempty_def, Matrix.vec_single_eq_const]
  have inhabited : IsNonempty J :=
    (SetTheoryMap.relation w.classMap_elementary nonemptyDef ![J]).mpr ⟨x, inJ⟩
  have left : J ⊆ D := fun t ht => (mem_inter_iff.mp ht).1
  have right : J ⊆ F := fun t ht => (mem_inter_iff.mp ht).2
  obtain ⟨r, rFn, rOnto⟩ := OpenTuring.SetTheory.Choice.subset_retraction left inhabited
  let chart := compose p r
  have chartFn : chart ∈ J ^ C := compose_function pFn rFn
  have chartOnto : range chart = J := OpenTuring.SetTheory.Choice.compose_onto rFn rfl rOnto
  have outerOnto : range chart.val = J.val := (class_range_val chart).symm.trans (congrArg Subtype.val chartOnto)
  obtain ⟨B, k, known, restricts⟩ := w.covered_restriction closed chart.property
    ((class_function_iff chart C J).mp chartFn) outerOnto
  let k' : Point := ⟨k, known⟩
  obtain ⟨z, _, entry⟩ := exists_of_mem_function (w.image_restriction_function (g := k') restricts) x inJ
  have same (domain h : Point) (T : V) (old : Restricts X U domain.val T h.val)
      (included : J ⊆ domain) (y : V) (reads : At E (w.classMap h).val a y) : z.val = y := by
    have subset : k ⊆ h.val := restricts.subset_of_domain old ((TransitiveClass.subset_iff J domain).mp included)
    have lifted : w.classMap k' ⊆ w.classMap h :=
      w.classMap_subset ((TransitiveClass.subset_iff k' h).mpr subset)
    have found : At E (w.classMap h).val a z.val :=
      (class_at_iff (w.classMap h) x z).mp ((at_iff_mem_kpair _ _ _).mpr (lifted _ entry))
    letI := IsFunction.of_mem ((class_function_iff (w.classMap h) (w.classMap domain) (w.classMap (range h))).mp
      (w.image_restriction_function old))
    exact IsFunction.unique ((at_iff_mem_kpair _ _ _).mp found) ((at_iff_mem_kpair _ _ _).mp reads)
  exact (same D g T original left b atB).symm.trans (same F h T' another right c atC)

/-- The next map intertwines the original embedding with its square. -/
theorem Witness.next_value_commutes (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) (a : Point) :
    NextMapAt X U (w.classMap a).val (w.classMap (w.classMap a)).val := by
  let f := Representative.constant a
  let D := range f.graph
  let s : Point := ⟨graph, w.proper⟩
  have inSeed : s.val ∈ X := w.seed_mem_carrier closed
  have atA := (class_at_iff f.graph s a).mpr ((f.value_at s a inSeed).mp
    (Representative.constant_value a s inSeed).symm)
  have aIn : a ∈ D := mem_range_of_kpair_mem ((at_iff_mem_kpair _ _ _).mp atA)
  have atImage : w.classMap a ∈ w.classMap D :=
    (mem_of_mem_functions (w.classMap_function f.class_function)
      ((at_iff_mem_kpair _ _ _).mp (w.classMap_graph atA))).2
  have span : D.val = range f.graph.val := class_range_val f.graph
  have fn : f.graph.val ∈ D.val ^ X := span.symm ▸ f.total
  obtain ⟨T, g, known, original⟩ := w.covered_restriction closed f.graph.property fn span.symm
  let h : Point := ⟨g, known⟩
  have edge := (class_at_iff h a (w.classMap a)).mpr
    ((original.2 a.val aIn _).mpr (w.classMap_at a))
  exact w.next_on_chart f.class_function original atImage (w.classMap_graph edge)

/-- The image of the old lower graph is the restriction of the next
map to the lower rank. It belongs to the constructible class. -/
theorem Witness.next_seed_graph (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    ∃ seed : V, RelativeConstructible X seed ∧ MapAt X U graph seed ∧ seed ∈ W ^ W ∧
      ∀ x ∈ W, ∀ y, At E seed x y ↔ NextMapAt X U x y := by
  let D := ⋃ˢ C
  let s : Point := ⟨graph, w.proper⟩
  let q := w.classMap s
  have name : D.val = W := w.lowerPoint_val
  have fixed : w.classMap D = D := w.classMap_lower
  have transitive : IsTransitive X := w.carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive w.heightOrdinal.toOrdinal.succ
  have sub : D ⊆ C := by
    apply (TransitiveClass.subset_iff D C).mpr
    rw [name]
    exact transitive.transitive W (w.carrier_eq_power_lower.symm ▸ self_mem_power W)
  have hit : κ ∈ D.val := name.symm ▸ w.moves_lower.1
  have inhabited : IsNonempty D := ⟨⟨κ, class_mem D.property hit⟩, hit⟩
  obtain ⟨p, pFn, onto⟩ := OpenTuring.SetTheory.Choice.subset_retraction sub inhabited
  have chartFn : p ∈ range p ^ C := onto.symm ▸ pFn
  have before : Restricts X U (range p).val W s.val := by
    rw [onto, name]
    exact w.codedRestriction
  have sFn : s ∈ D ^ D := by
    apply (class_function_iff s D D).mpr
    rw [name]
    exact w.restriction.1
  have qFn : q ∈ D ^ D := by
    have fn := w.classMap_function sFn
    rwa [fixed] at fn
  have outer : q.val ∈ W ^ W := by
    have function := (class_function_iff q D D).mp qFn
    rwa [name] at function
  refine ⟨q.val, q.property, w.classMap_at s, outer, fun x hx y => ?_⟩
  have included : x ∈ D.val := by rw [name]; exact hx
  let a : Point := ⟨x, class_mem D.property included⟩
  have inD : a ∈ D := included
  have enters : a ∈ w.classMap (range p) := by
    rw [onto, fixed]
    exact inD
  constructor
  · intro edge
    let b : Point := ⟨y, graph_value_in_class q edge⟩
    exact w.next_on_chart chartFn before enters ((class_at_iff q a b).mpr edge)
  · intro maps
    obtain ⟨b, _, edge⟩ := exists_of_mem_function qFn a inD
    have atB : At Rel q a b := (at_iff_mem_kpair _ _ _).mpr edge
    have same := w.next_value_unique closed (w.next_on_chart chartFn before enters atB) maps
    exact same ▸ (class_at_iff q a b).mp atB

end Class

/-- Separate the next measure on the constructible subsets of the
carrier, using the next map and the image of the lower graph. -/
theorem Witness.next_measure_candidate {height κ W X U graph : V} (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    ∃ seed μ : V, seed ∈ X ∧ RelativeConstructible X seed ∧ MapAt X U graph seed ∧
      ∀ A, A ∈ μ ↔ A ⊆ X ∧ RelativeConstructible X A ∧ ∃ B, NextMapAt X U A B ∧ seed ∈ B := by
  obtain ⟨seed, ⟨known, mapped⟩, _⟩ := w.class_image w.proper
  have seedIn : seed ∈ X :=
    (w.map_mem_iff w.proper (base_in_class X) mapped w.fixesCarrier).mp (w.seed_mem_carrier closed)
  let accepts (A : V) := RelativeConstructible X A ∧ ∃ B, NextMapAt X U A B ∧ seed ∈ B
  have defined : ℒₛₑₜ-predicate[V] accepts := by
    have constructible := (relativeConstructible_defines (V := V)).to_definable
    have next := nextMapAt_definable X U
    unfold accepts
    definability
  refine ⟨seed, sep (℘ X) accepts defined, seedIn, known, mapped, fun A => ?_⟩
  simp only [mem_sep_iff, mem_power_iff, accepts]

end OpenTuring.Theory.I0.Iteration
