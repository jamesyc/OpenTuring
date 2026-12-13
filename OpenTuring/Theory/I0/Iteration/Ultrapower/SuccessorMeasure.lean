module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Limit.StageMaps
public import OpenTuring.Theory.I0.Iteration.Ultrapower.NormalizedMeasure
public import OpenTuring.Theory.I0.Iteration.Ultrapower.SuccessorElementarity

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Coding.SetAssignments (At_definable at_defines at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs (atDef)

open OpenTuring.SetTheory.Rank (cumulativeLevel_mono)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {height κ W X U graph : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => ConstructiblePoint X
local notation "C" => basePoint X
local notation "Rel" => (fun (a b : Point) => a ∈ b)
local notation "E" => (fun (a b : V) => a ∈ b)

attribute [local irreducible] MapAt

/-- The filter defined by the next map is an ultrafilter on the
constructible subsets of the carrier. -/
theorem Witness.next_ultrafilter (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    ∃ seed μ : V, seed ∈ X ∧ RelativeConstructible X seed ∧ MapAt X U graph seed ∧
      UltrafilterOn X μ ∧
      ∀ A, A ∈ μ ↔ A ⊆ X ∧ RelativeConstructible X A ∧ ∃ B, NextMapAt X U A B ∧ seed ∈ B := by
  obtain ⟨seed, μ, seedIn, known, mapped, measured⟩ := w.next_measure_candidate closed
  let k := w.nextClassMap closed
  have elementary : Elementary Rel k := w.nextClassMap_elementary closed
  let point (A : V) (h : RelativeConstructible X A) : Point := ⟨A, h⟩
  let image (A : V) (_ : A ⊆ X) (h : RelativeConstructible X A) : V := (k (point A h)).val
  have reads (A : V) :
      A ∈ μ ↔ ∃ (sub : A ⊆ X) (h : RelativeConstructible X A), seed ∈ image A sub h := by
    rw [measured]
    constructor
    · rintro ⟨sub, h, B, atB, hit⟩
      have same : B = image A sub h := w.nextClassMap_value closed (point A h) atB
      exact ⟨sub, h, same ▸ hit⟩
    · rintro ⟨sub, h, hit⟩
      exact ⟨sub, h, image A sub h, w.nextClassMap_at closed (point A h), hit⟩
  have fixed : k C = C := w.nextClassMap_carrier closed
  have emptyDef : DefinedFunction (fun _ : Fin 0 → Point => (∅ : Point)) isEmpty :=
    .mk fun v => by simpa [isEmpty, SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  have empty : k (∅ : Point) = ∅ := SetTheoryMap.preservesFunction elementary emptyDef (![] : Fin 0 → Point)
  have subsetDef : Defined (fun v : Fin 2 → Point => v 0 ⊆ v 1) isSubsetOf :=
    .mk fun v => by simp [isSubsetOf, subset_def]
  refine ⟨seed, μ, seedIn, known, mapped, ?_, measured⟩
  refine ultrafilter_of_seed_images image reads (congrArg Subtype.val fixed) ?_ ?_ ?_ ?_ seedIn
  · intro A sub h zero
    have isEmpty : point A h = (∅ : Point) := Subtype.ext (zero.trans TransitiveClass.empty_val.symm)
    change (k (point A h)).val = (∅ : V)
    rw [isEmpty, empty, TransitiveClass.empty_val]
  · intro A B subA hA subB hB included
    let a := point A hA
    let b := point B hB
    have internal := (TransitiveClass.subset_iff a b).mpr included
    exact (TransitiveClass.subset_iff (k a) (k b)).mp
      ((SetTheoryMap.relation elementary subsetDef ![a, b]).mp internal)
  · intro A B subA hA subB hB sub h
    let a := point A hA
    let b := point B hB
    have shape : point (A ∩ B) h = a ∩ b := Subtype.ext (TransitiveClass.inter_val a b).symm
    have moved : k (a ∩ b) = k a ∩ k b := SetTheoryMap.preservesFunction elementary inter.defined ![a, b]
    change (k (point (A ∩ B) h)).val = (k a).val ∩ (k b).val
    rw [shape, moved, TransitiveClass.inter_val]
  · intro A subA hA sub h
    let a := point A hA
    have shape : point (X \ A) h = C \ a := Subtype.ext (TransitiveClass.sdiff_val C a).symm
    have moved : k (C \ a) = k C \ k a := SetTheoryMap.preservesFunction elementary sdiff.defined ![C, a]
    change (k (point (X \ A) h)).val = (k C).val \ (k a).val
    rw [shape, moved, TransitiveClass.sdiff_val]

private def GeneratedBy (j : Point → Point) (seed a : Point) : Prop :=
  ∃ f : Representative X, At Rel (j f.graph) seed a

private def evaluateGraphDef : SetTheorySemisentence 4 :=
  “A p q r. ∀ t ∈ A, ∃ a b c, !value.dfn a p t ∧ !value.dfn b q t ∧ !value.dfn c a b ∧ !atDef r t c”

private theorem evaluateGraph_defines :
    Defined (fun v : Fin 4 → Point => ∀ t ∈ v 0,
      At Rel (v 3) t (value (value (v 1) t) (value (v 2) t))) evaluateGraphDef :=
  .mk fun v => by simp [evaluateGraphDef, value.defined.iff, at_defines.iff, Matrix.comp_vecCons',
    Function.comp_def, Matrix.vec_single_eq_const]

private theorem generated_evaluate {j : Point → Point} (elementary : Elementary Rel j)
    (fixed : j C = C) {seed f x y : Point} (inside : seed ∈ C)
    (function : IsFunction f) (atY : At Rel f x y)
    (fKnown : GeneratedBy j seed f) (xKnown : GeneratedBy j seed x) : GeneratedBy j seed y := by
  obtain ⟨p, atF⟩ := fKnown
  obtain ⟨q, atX⟩ := xKnown
  let op (t : Point) := value (value p.graph t) (value q.graph t)
  have defined : ℒₛₑₜ-function₁ op := by unfold op; definability
  let r := Representative.ofDefinable op defined
  have reads (t : Point) (ht : t ∈ C) : At Rel r.graph t (op t) :=
    (class_at_iff r.graph t (op t)).mpr
      ((r.value_at t (op t) ht).mp (Representative.ofDefinable_value op defined t ht).symm)
  have moved := (SetTheoryMap.relation elementary evaluateGraph_defines ![C, p.graph, q.graph, r.graph]).mp reads
  change ∀ t ∈ j C, At Rel (j r.graph) t (value (value (j p.graph) t) (value (j q.graph) t)) at moved
  rw [fixed] at moved
  have isFunction (a : Representative X) : IsFunction (j a.graph) := IsFunction.of_mem
    ((SetTheoryMap.relation elementary OpenTuring.SetTheory.Graphs.functionGraph_defines ![a.graph, range a.graph, C]).mp a.class_function)
  letI := isFunction p
  letI := isFunction q
  letI := function
  have pVal : value (j p.graph) seed = f := OpenTuring.SetTheory.Graphs.value_of_entry ((at_iff_mem_kpair _ _ _).mp atF)
  have qVal : value (j q.graph) seed = x := OpenTuring.SetTheory.Graphs.value_of_entry ((at_iff_mem_kpair _ _ _).mp atX)
  have result : value f x = y := OpenTuring.SetTheory.Graphs.value_of_entry ((at_iff_mem_kpair _ _ _).mp atY)
  refine ⟨r, ?_⟩
  have reads := moved seed inside
  rwa [pVal, qVal, result] at reads

private theorem generated_on_carrier {j : Point → Point} (elementary : Elementary Rel j)
    (fixed : j C = C) {D seed a : Point} (dfixed : j D = D)
    (inside : seed ∈ C) (subset : a ⊆ D) (function : IsFunction seed)
    (restriction : ∀ x ∈ D, At Rel seed x (j x)) :
    GeneratedBy j seed a := by
  let p := preimageRepresentative D a
  have original : IsPreimageGraph C D a p.graph := by
    refine ⟨p.class_function, fun t ht => ?_⟩
    have atT := (p.value_at t _ ht).mp (preimageRepresentative_point D a t ht).symm
    exact (at_iff_mem_kpair _ _ _).mp ((class_at_iff p.graph t _).mpr atT)
  have moved := (SetTheoryMap.relation elementary preimageGraph_defines ![C, D, a, p.graph]).mp original
  change IsPreimageGraph (j C) (j D) (j a) (j p.graph) at moved
  rw [fixed, dfixed] at moved
  letI := function
  have recovered : boundedPreimage D seed (j a) = a := by
    apply mem_ext_iff.mpr
    intro t
    rw [mem_boundedPreimage_at]
    constructor
    · rintro ⟨inD, y, belongs, edge⟩
      have same := IsFunction.unique ((at_iff_mem_kpair _ _ _).mp edge)
        ((at_iff_mem_kpair _ _ _).mp (restriction t inD))
      exact (elementary.mem_iff t a).mpr (same ▸ belongs)
    · intro ht
      have inD := subset t ht
      exact ⟨inD, j t, (elementary.mem_iff t a).mp ht, restriction t inD⟩
  have edge := moved.2 seed inside
  rw [recovered] at edge
  exact ⟨p, (at_iff_mem_kpair _ _ _).mpr edge⟩

/-- The next lower graph generates the whole class. The generated
points contain the original embedding's range and its seed, and
they are closed under evaluating graphs at generated arguments. -/
theorem Witness.next_seed_generates (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) (seed : Point)
    (isImage : MapAt X U graph seed.val) (inside : seed ∈ C) :
    ∀ a : Point, ∃ f : Representative X, At Rel (w.nextClassMap closed f.graph) seed a := by
  let k := w.nextClassMap closed
  let s : Point := ⟨graph, w.proper⟩
  let D := ⋃ˢ C
  have elementary : Elementary Rel k := w.nextClassMap_elementary closed
  have fixed : k C = C := w.nextClassMap_carrier closed
  have dfixed : k D = D := by
    have moved := SetTheoryMap.preservesFunction elementary sUnion.defined ![C]
    change k D = ⋃ˢ (k C) at moved
    rwa [fixed] at moved
  obtain ⟨actual, _, actualImage, function, reads⟩ := w.next_seed_graph closed
  have same : actual = seed.val :=
    (w.classMap_value s actual actualImage).symm.trans (w.classMap_value s seed.val isImage)
  have name : D.val = W := w.lowerPoint_val
  have seedFn : seed ∈ D ^ D := by
    apply (class_function_iff seed D D).mpr
    simpa only [same, name] using function
  have restriction (x : Point) (hx : x ∈ D) : At Rel seed x (k x) := by
    apply (class_at_iff seed x (k x)).mpr
    have raw : x.val ∈ W := name ▸ (show x.val ∈ D.val from hx)
    rw [← same]
    exact (reads x.val raw _).mpr (w.nextClassMap_at closed x)
  have kSeed : seed = w.classMap s := Subtype.ext (w.classMap_value s seed.val isImage).symm
  have hasImage (a : Point) : GeneratedBy k seed (w.classMap a) := by
    obtain ⟨p, atA⟩ := w.proper_seed_generates closed a
    let q := w.classMap p.graph
    have qFn : q ∈ w.classMap (range p.graph) ^ C := by
      have fn := w.classMap_function p.class_function
      rwa [w.classMap_carrier] at fn
    let q' : Representative X :=
      ⟨q, mem_function_range_of_mem_function ((class_function_iff q C (w.classMap (range p.graph))).mp qFn)⟩
    have transports : w.classMap q = k q :=
      Subtype.ext (w.nextClassMap_value closed q (w.next_value_commutes closed p.graph))
    refine ⟨q', ?_⟩
    change At Rel (k q) seed (w.classMap a)
    rw [← transports, kSeed]
    exact w.classMap_graph atA
  have sIn : s ∈ C := w.seed_mem_carrier closed
  have sSub : s ⊆ D := by
    apply (TransitiveClass.subset_iff s D).mpr
    rw [name]
    have raw : s.val ∈ X := sIn
    exact mem_power_iff.mp (w.carrier_eq_power_lower ▸ raw)
  have sKnown : GeneratedBy k seed s :=
    generated_on_carrier elementary fixed dfixed inside sSub (IsFunction.of_mem seedFn) restriction
  intro a
  obtain ⟨p, atA⟩ := w.proper_seed_generates closed a
  exact generated_evaluate elementary fixed inside (IsFunction.of_mem (w.classMap_function p.class_function))
    atA (hasImage p.graph) sKnown

private def NextSeedValue (X U seed f y : V) : Prop :=
  ∃ F, NextMapAt X U f F ∧ At E F seed y

private theorem nextSeedValue_definable (X U seed : V) : ℒₛₑₜ-relation[V] (NextSeedValue X U seed) := by
  have mapped := nextMapAt_definable X U
  have edge := At_definable (V := V)
  unfold NextSeedValue
  definability

/-- The successor measure realizes the exact set-coded ultrapower.
Its map agrees pointwise with the map constructed on carrier domains. -/
theorem Witness.next_ultrapower (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    ∃ seed μ : V, seed ∈ X ∧ RelativeConstructible X seed ∧ MapAt X U graph seed ∧
      UltrafilterOn X μ ∧ OpenTuring.Theory.I0.realizesUltrapowerDef.Evalb ![X, μ] ∧
      (∀ A, A ∈ μ ↔ A ⊆ X ∧ RelativeConstructible X A ∧ ∃ B, NextMapAt X U A B ∧ seed ∈ B) ∧
      ∀ (a : Point) (b : V), MapAt X μ a.val b ↔ NextMapAt X U a.val b := by
  obtain ⟨seed, μ, seedIn, known, atSeed, filter, measured⟩ := w.next_ultrafilter closed
  let k := w.nextClassMap closed
  have elementary : Elementary Rel k := w.nextClassMap_elementary closed
  have fixed : k C = C := w.nextClassMap_carrier closed
  let s : Point := ⟨seed, known⟩
  have value (f : Representative X) (y : Point) :
      NextSeedValue X U seed f.graph.val y.val ↔ At Rel (k f.graph) s y := by
    have reading := class_at_iff (k f.graph) s y
    constructor
    · rintro ⟨F, mapped, edge⟩
      apply reading.mpr
      have same : F = (k f.graph).val := w.nextClassMap_value closed f.graph mapped
      rw [← same]
      exact edge
    · exact fun edge => ⟨_, w.nextClassMap_at closed f.graph, reading.mp edge⟩
  have total (f : V) (hf : Admissible X f) : ∃! y, RelativeConstructible X y ∧ NextSeedValue X U seed f y := by
    obtain ⟨r, rfl⟩ := (representative_eval X f).mp hf
    obtain ⟨a, edge, unique⟩ := exists_unique_of_mem_function (image_graph_function elementary fixed r) s seedIn
    refine ⟨a.val, ⟨a.property, (value r a).mpr ((at_iff_mem_kpair _ _ _).mpr edge)⟩, ?_⟩
    rintro z ⟨known, atZ⟩
    let b : Point := ⟨z, known⟩
    exact congrArg Subtype.val (unique b ((at_iff_mem_kpair _ _ _).mp ((value r b).mp atZ)))
  have onto (y : V) (hy : RelativeConstructible X y) : ∃ f, Admissible X f ∧ NextSeedValue X U seed f y := by
    let b : Point := ⟨y, hy⟩
    obtain ⟨r, atY⟩ := w.next_seed_generates closed s atSeed seedIn b
    exact ⟨r.graph.val, (representative_eval X _).mpr ⟨r, rfl⟩, (value r b).mpr atY⟩
  have compare (f g : V) (hf : Admissible X f) (hg : Admissible X g) (a b : V)
      (ha : RelativeConstructible X a) (hb : RelativeConstructible X b)
      (atA : NextSeedValue X U seed f a) (atB : NextSeedValue X U seed g b) :
      (a = b ↔ CodeEqual μ f g) ∧ (a ∈ b ↔ CodeMember μ f g) := by
    obtain ⟨r, rfl⟩ := (representative_eval X f).mp hf
    obtain ⟨t, rfl⟩ := (representative_eval X g).mp hg
    let p : Point := ⟨a, ha⟩
    let q : Point := ⟨b, hb⟩
    have eqDef : ℒₛₑₜ-relation (Eq : Point → Point → Prop) via “x y. x = y” := .mk fun v => by simp
    have membershipDef : ℒₛₑₜ-relation Rel via “x y. x ∈ y” := .mk fun v => by simp
    have reads {R : Point → Point → Prop} {φ : SetTheorySemisentence 2} (defined : ℒₛₑₜ-relation R via φ) :
        (binaryEvent r t R defined.to_definable).val ∈ μ ↔ R p q := by
      let A := binaryEvent r t R defined.to_definable
      have eventReads : A.val ∈ μ ↔ s ∈ k A := by
        rw [measured]
        constructor
        · rintro ⟨_, _, B, mapped, hits⟩
          have same : B = (k A).val := w.nextClassMap_value closed A mapped
          show seed ∈ (k A).val
          exact same ▸ hits
        · exact fun hits => ⟨binaryEvent_subset r t R defined.to_definable, A.property,
            (k A).val, w.nextClassMap_at closed A, hits⟩
      exact eventReads.trans (image_event elementary fixed defined r t s p q seedIn
        ((value r p).mp atA) ((value t q).mp atB))
    have equality : p = q ↔ a = b := Subtype.ext_iff
    exact ⟨equality.symm.trans ((ultrapower_equality_event μ filter r t).trans (reads eqDef)).symm,
      ((ultrapower_membership_event μ filter r t).trans (reads membershipDef)).symm⟩
  obtain ⟨realizes, computes⟩ := realizes_of_seed_evaluation filter (NextSeedValue X U seed)
    (nextSeedValue_definable X U seed) total onto compare
  refine ⟨seed, μ, seedIn, known, atSeed, filter, realizes, measured, fun a b => ?_⟩
  let f := Representative.constant a
  have admissible : Admissible X f.graph.val := (representative_eval X _).mpr ⟨f, rfl⟩
  rw [embedding_at_eval a b, computes f.graph.val admissible b]
  have atA := image_constant_at_seed elementary fixed s seedIn a
  constructor
  · rintro ⟨knownB, evaluation⟩
    let x : Point := ⟨b, knownB⟩
    letI := IsFunction.of_mem (image_graph_function elementary fixed f)
    have same : (k a).val = b := congrArg Subtype.val (IsFunction.unique
      ((at_iff_mem_kpair _ _ _).mp atA) ((at_iff_mem_kpair _ _ _).mp ((value f x).mp evaluation)))
    exact same ▸ w.nextClassMap_at closed a
  · intro edge
    have same : b = (k a).val := w.nextClassMap_value closed a edge
    have evaluation : RelativeConstructible X (k a).val ∧ NextSeedValue X U seed f.graph.val (k a).val :=
      ⟨(k a).property, (value f (k a)).mpr atA⟩
    exact same.symm ▸ evaluation

private def fixesBelowDef : SetTheorySemisentence 2 :=
  “a g. ∀ t ∈ a, !atDef g t t”

private theorem fixesBelow_defines :
    Defined (fun v : Fin 2 → Point => ∀ t ∈ v 0, At Rel (v 1) t t) fixesBelowDef :=
  .mk fun v => by simp [fixesBelowDef, at_defines.iff, Matrix.vec_single_eq_const,
    Matrix.comp_vecCons', Function.comp_def]

/-- The successor construction produces a witness of the same exact
I₀ axiom, at the same height and carrier. -/
theorem Witness.successor_witness (w : Witness height κ W X U graph)
    (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal) :
    ∃ κ' μ seed : V, Witness height κ' W X μ seed ∧
      MapAt X U κ κ' ∧
      MapAt X U graph seed ∧
      (∀ A, A ∈ μ ↔ A ⊆ X ∧ RelativeConstructible X A ∧ ∃ B, NextMapAt X U A B ∧ seed ∈ B) ∧
      ∀ (a : Point) b, MapAt X μ a.val b ↔ NextMapAt X U a.val b := by
  obtain ⟨seed, μ, _, known, mapped, filter, realizes, measured, maps⟩ := w.next_ultrapower closed
  let s : Point := ⟨graph, w.proper⟩
  let heightPoint : Point := ⟨height, OpenTuring.SetTheory.Classes.ordinal_in_class X w.heightOrdinal.toOrdinal⟩
  let κp : Point := ⟨κ, OpenTuring.SetTheory.Classes.ordinal_in_class X w.criticalOrdinal.toOrdinal⟩
  let γ := w.heightOrdinal.toOrdinal
  let j := w.classMap
  let k := w.nextClassMap closed
  have elementary : Elementary Rel k := w.nextClassMap_elementary closed
  have value (a : Point) (b : V) : MapAt X μ a.val b ↔ b = (k a).val :=
    (maps a b).trans ⟨w.nextClassMap_value closed a, fun h => h.symm ▸ w.nextClassMap_at closed a⟩
  have fixCarrier := w.nextClassMap_carrier closed
  have jHeight : w.classMap heightPoint = heightPoint := Subtype.ext (w.classMap_value heightPoint height w.fixesHeight)
  have atHeight : NextMapAt X U height height := by
    simpa only [jHeight] using w.next_value_commutes closed heightPoint
  have νOrdinal : IsOrdinal (j κp).val :=
    (TransitiveClass.ordinal_iff (j κp)).mp ((SetTheoryMap.relation w.classMap_elementary IsOrdinal.defined ![κp]).mp
      ((TransitiveClass.ordinal_iff κp).mpr w.criticalOrdinal))
  have νBelow : (j κp).val ∈ height :=
    (w.map_mem_iff κp.property heightPoint.property (w.classMap_at κp) w.fixesHeight).mp w.below
  have changed : ¬ MapAt X μ (j κp).val (j κp).val := by
    intro h
    have same := w.next_value_unique closed ((maps (j κp) _).mp h) (w.next_value_commutes closed κp)
    have eq : j κp = j (j κp) := Subtype.ext same
    have reflects := w.classMap_elementary ((.eq 0 1 : OpenTuring.FirstOrder.MembershipFragment.Formula 2))
      (![κp, j κp] : Fin 2 → Point)
    change κp = j κp ↔ j κp = j (j κp) at reflects
    have sameκ : (j κp).val = κ := congrArg Subtype.val (reflects.mpr eq).symm
    have edge := w.classMap_at κp
    change MapAt X U κ (j κp).val at edge
    rw [sameκ] at edge
    exact w.movesCritical edge
  obtain ⟨q, _, qImage, qFn, qReads⟩ := w.next_seed_graph closed
  have sameSeed : q = seed := (w.classMap_value s q qImage).symm.trans (w.classMap_value s seed mapped)
  rw [sameSeed] at qFn qReads
  let newSeed : Point := ⟨seed, known⟩
  have seedImage : w.classMap s = newSeed := Subtype.ext (w.classMap_value s seed mapped)
  have lowerTrans : IsTransitive W := w.lowerLevel.symm ▸ OpenTuring.SetTheory.Rank.level_transitive γ
  have originalFixes (a : Point) (ha : a ∈ κp) : At Rel s a a := by
    have inW : a.val ∈ W := lowerTrans.transitive κ w.moves_lower.1 a.val ha
    exact (class_at_iff s a a).mpr ((w.codedRestriction.2 a.val inW a.val).mpr (w.fixesBelow _ ha))
  have movedFixes := (SetTheoryMap.relation w.classMap_elementary fixesBelow_defines ![κp, s]).mp originalFixes
  change ∀ a ∈ j κp, At Rel (w.classMap s) a a at movedFixes
  rw [seedImage] at movedFixes
  have earlier : ∀ a ∈ (j κp).val, MapAt X μ a a := by
    intro a ha
    let x : Point := ⟨a, class_mem (j κp).property ha⟩
    have small := w.heightOrdinal.toIsTransitive.transitive (j κp).val νBelow a ha
    have inW : a ∈ W := w.lowerLevel.symm ▸ OpenTuring.SetTheory.Rank.ordinal_subset_level γ a small
    exact (maps x a).mpr ((qReads a inW a).mp ((class_at_iff newSeed x x).mp (movedFixes x ha)))
  have restrict : Restricts X μ W W seed := ⟨qFn, fun a ha b =>
    let point : Point := ⟨a, class_mem (class_mem (basePoint X).property
      (w.carrier_eq_power_lower.symm ▸ self_mem_power W)) ha⟩
    (qReads a ha b).trans (maps point b).symm⟩
  have cTrans : IsTransitive X := w.carrier.symm ▸ OpenTuring.SetTheory.Rank.level_transitive γ.succ
  obtain ⟨g, _, gElementary, gReads⟩ := w.restricts_fixed_transitive (basePoint X).property cTrans w.fixesCarrier
  have fixNatural : ∀ x ∈ (ω : Point), k x = x := by
    intro x hx
    have ambient : x.val ∈ (ω : V) := (TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show x.val ∈ (ω : Point).val from hx)
    have inX : x.val ∈ X := Eq.mpr (congrArg (fun Z : V => x.val ∈ Z) w.carrier)
      (cumulativeLevel_mono (le_of_lt γ.lt_succ) _ (w.naturals_below_height _ ambient))
    have fixed : w.classMap x = x := Subtype.ext (w.classMap_value x x.val
      ((gReads x.val inX x.val).mp (fixes_natural_ordinals cTrans gElementary x.val ambient inX)))
    have next : NextMapAt X U x.val x.val := by
      simpa only [fixed] using w.next_value_commutes closed x
    exact (Subtype.ext (w.nextClassMap_value closed x next)).symm
  refine ⟨(j κp).val, μ, seed, ⟨w.even, νOrdinal, νBelow, w.lowerLevel, w.carrier,
    (ultrafilter_eval X μ).mpr filter, realizes, (maps C X).mpr ?_, (maps heightPoint height).mpr atHeight,
    changed, earlier, restricts_iff.mp restrict, known,
    stage_graphs_from_self γ closed w.naturals_below_height w.carrier elementary value fixCarrier fixNatural⟩,
    w.classMap_at κp, mapped, measured, maps⟩
  have atCarrier := w.nextClassMap_at closed (basePoint X)
  rw [fixCarrier] at atCarrier
  exact atCarrier

end OpenTuring.Theory.I0.Iteration
