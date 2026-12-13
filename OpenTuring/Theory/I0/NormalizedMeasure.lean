module
public import OpenTuring.Theory.I0.ProperSeed
public import OpenTuring.Theory.I0.CoveredRestriction
public import OpenTuring.Theory.I0.UltrapowerRealization

/-! Normalize the witness measure by evaluating image graphs at the
proper lower restriction. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (atDef)

open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint TransitiveClass)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def SeedValue (X U seed f y : V) : Prop :=
  ∃ g, MapAt X U f g ∧ ⟨seed, y⟩ₖ ∈ g

attribute [local irreducible] MapAt Witness.classMap
set_option maxRecDepth 2000

theorem seedValue_definable (X U seed : V) : ℒₛₑₜ-relation[V] (SeedValue X U seed) := by
  have map := map_at_definable X U
  unfold SeedValue
  definability

private def eventDef (φ : SetTheorySemisentence 2) : SetTheorySemisentence 4 :=
  “a c f g. ∀ t, t ∈ a ↔ t ∈ c ∧ ∃ x y, !atDef f t x ∧ !atDef g t y ∧ !φ x y”

variable {height κ lower X U graph : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "W" => ConstructiblePoint X
local notation "C" => basePoint X

private theorem event_read (φ : SetTheorySemisentence 2) (A carrier f g : W) :
    (eventDef φ).Evalb ![A, carrier, f, g] ↔ ∀ t, t ∈ A ↔ t ∈ carrier ∧
      ∃ x y, (⟨t,x⟩ₖ : W) ∈ f ∧ (⟨t,y⟩ₖ : W) ∈ g ∧ φ.Evalb ![x, y] := by
  have reads (x y : W) : φ.Eval (x :> fun _ : Fin 1 => y) Empty.elim ↔ φ.Evalb ![x,y] := by
    simp only [Matrix.vec_single_eq_const]
  simp [eventDef, at_defines.iff, reads, Function.comp_def, Matrix.comp_vecCons', Matrix.vec_single_eq_const,
    -Subtype.forall, -Subtype.exists]

theorem Witness.image_function (w : Witness height κ lower X U graph) (f : Representative X) :
    w.classMap f.graph ∈ ((w.classMap (range f.graph) : W) ^ C : W) := by
  have fixC : w.classMap C = C := Subtype.ext (w.classMap_value C w.fixesCarrier)
  have mapped := w.classMap_function f.class_function
  rwa [fixC] at mapped

theorem Witness.seedValue_iff (w : Witness height κ lower X U graph) (f : Representative X) (s a : W) :
    SeedValue X U s.val f.graph.val a.val ↔ (⟨s,a⟩ₖ : W) ∈ w.classMap f.graph := by
  change (∃ g, MapAt X U f.graph.val g ∧ ⟨s.val,a.val⟩ₖ ∈ g) ↔ _
  rw [class_entry_iff (w.classMap f.graph) s a]
  exact ⟨fun ⟨g, edge, entry⟩ => (w.classMap_value f.graph edge).symm ▸ entry,
    fun entry => ⟨(w.classMap f.graph).val, w.classMap_at f.graph, entry⟩⟩

private theorem Witness.compare_seed_events (w : Witness height κ lower X U graph)
    {μ : V} (filter : ConstructibleUltrafilter X μ) (s : W) (inside : s ∈ (C : W))
    (measured : ∀ a : V, a ∈ μ ↔ a ⊆ X ∧ RelativeConstructible X a ∧
      ∃ b, MapAt X U a b ∧ s.val ∈ b)
    (f g : Representative X) (p q : W)
    (xf : (⟨s,p⟩ₖ : W) ∈ w.classMap f.graph) (yg : (⟨s,q⟩ₖ : W) ∈ w.classMap g.graph)
    (φ : SetTheorySemisentence 2) :
    Large μ (fun t => φ.Evalb ![value f.graph t, value g.graph t]) ↔ φ.Evalb ![p,q] := by
  let P (t : W) := φ.Evalb ![value f.graph t, value g.graph t]
  have defined : ℒₛₑₜ-predicate[W] P := by
    let : ℒₛₑₜ-relation[W] (fun a b => φ.Evalb ![a,b]) := by
      refine ⟨Rewriting.emb φ, fun v => ?_⟩
      simp only [Semiformula.eval_emb, ← Matrix.fun_eq_vec_two v, Semiformula.Evalb.eq_1]
    exact DefinableRel.comp (P := fun a b => φ.Evalb ![a,b])
      (DefinableFunction₂.comp (F := value) (DefinableFunction.const f.graph) (DefinableFunction.projection 0))
      (DefinableFunction₂.comp (F := value) (DefinableFunction.const g.graph) (DefinableFunction.projection 0))
  let A := sep (C : W) P defined
  have read (t : W) : t ∈ A ↔ t ∈ C ∧ P t := mem_sep_iff
  have classBound : A.val ⊆ X := (TransitiveClass.subset_iff A C).mp (fun t ht => ((read t).mp ht).1)
  have measureIff : A.val ∈ μ ↔ s ∈ w.classMap A := by
    constructor
    · intro h
      obtain ⟨_, _, b, edge, flagged⟩ := (measured A.val).mp h
      change s.val ∈ (w.classMap A).val
      rwa [w.classMap_value A edge]
    · exact fun h => (measured A.val).mpr ⟨classBound, A.property, _, w.classMap_at A, h⟩
  have largeIff : Large μ P ↔ A.val ∈ μ := by
    constructor
    · rintro ⟨B, hB, witness⟩
      apply filter.upward B.val hB A.val ?_ classBound A.property
      intro t ht
      let z : W := ⟨t, class_mem B.property ht⟩
      exact (read z).mpr ⟨(filter.confined B.val hB).1 t ht, witness z ht⟩
    · exact fun h => ⟨A, h, fun t ht => ((read t).mp ht).2⟩
  have original : (eventDef φ).Evalb ![A,C,f.graph,g.graph] := by
    apply (event_read φ A C f.graph g.graph).mpr
    intro t
    rw [read]
    refine and_congr_right fun ht => ?_
    constructor
    · intro truth
      exact ⟨value f.graph t, value g.graph t, f.value_entry t ht, g.value_entry t ht, truth⟩
    · rintro ⟨x,y,fx,gy,truth⟩
      have first := f.value_of_entry t x ht fx
      have second := g.value_of_entry t y ht gy
      simpa only [P, first, second] using truth
  have fixC : w.classMap C = C := Subtype.ext (w.classMap_value C w.fixesCarrier)
  have mapped := (w.classMap_elementary (eventDef φ) ![A,C,f.graph,g.graph]).mp original
  have args : w.classMap ∘ (![A,C,f.graph,g.graph] : Fin 4 → W) =
      ![w.classMap A,C,w.classMap f.graph,w.classMap g.graph] := by
    simp [Function.comp_def, Matrix.comp_vecCons', Matrix.vec_single_eq_const, fixC]
  rw [args] at mapped
  refine largeIff.trans (measureIff.trans (?_ : s ∈ w.classMap A ↔ _))
  rw [(event_read φ _ _ _ _).mp mapped s]
  refine ⟨?_, fun h => ⟨inside,p,q,xf,yg,h⟩⟩
  rintro ⟨_,x,y,hx,hy,truth⟩
  have equalX := (exists_unique_of_mem_function (w.image_function f) s inside).unique hx xf
  have equalY := (exists_unique_of_mem_function (w.image_function g) s inside).unique hy yg
  simpa only [equalX, equalY] using truth

/-- At the proper seed, image-graph evaluation is an isomorphism
between the derived ultrapower and the constructible class. -/
theorem Witness.normalized_seed_evaluation (w : Witness height κ lower X U graph)
    (closed : ∀ α < w.heightOrdinal.toOrdinal, α.succ < w.heightOrdinal.toOrdinal) :
    ∃ μ, ConstructibleUltrafilter X μ ∧
      (∀ a, a ∈ μ ↔ a ⊆ X ∧ RelativeConstructible X a ∧
        ∃ b, MapAt X U a b ∧ graph ∈ b) ∧ SeedEvaluation X μ (SeedValue X U graph) := by
  obtain ⟨μ, filter, measured⟩ := w.derived_ultrafilter (w.seed_mem_carrier closed)
  let s : W := ⟨graph, w.proper⟩
  have inside : s ∈ (C : W) := w.seed_mem_carrier closed
  refine ⟨μ, filter, measured, ⟨seedValue_definable X U graph, ?_, ?_, ?_⟩⟩
  · intro f hf
    obtain ⟨r, rfl⟩ := (representative_eval X f).mp hf
    obtain ⟨y, entry, unique⟩ := exists_unique_of_mem_function (w.image_function r) s inside
    refine ⟨y.val, ⟨y.property, (w.seedValue_iff r s y).mpr entry⟩, ?_⟩
    intro z hz
    let a : W := ⟨z, hz.1⟩
    exact congrArg (fun x : W => x.val) (unique a ((w.seedValue_iff r s a).mp hz.2))
  · intro y hy
    let a : W := ⟨y, hy⟩
    obtain ⟨r, entry⟩ := w.proper_seed_generates closed a
    exact ⟨r.graph.val, r.admissible, (w.seedValue_iff r s a).mpr entry⟩
  · intro f g x y hf hg xClass yClass xValue yValue
    obtain ⟨p, rfl⟩ := (representative_eval X f).mp hf
    obtain ⟨q, rfl⟩ := (representative_eval X g).mp hg
    let a : W := ⟨x,xClass⟩
    let b : W := ⟨y,yClass⟩
    have first := (w.seedValue_iff p s a).mp xValue
    have second := (w.seedValue_iff q s b).mp yValue
    have eq := w.compare_seed_events filter s inside measured p q a b first second “x y. x = y”
    have mem := w.compare_seed_events filter s inside measured p q a b first second “x y. x ∈ y”
    refine ⟨?_, ?_⟩
    · change Large μ (fun t => value p.graph t = value q.graph t) ↔ a = b at eq
      exact Subtype.ext_iff.symm.trans (eq.symm.trans (representative_equal filter p q).symm)
    · change Large μ (fun t => value p.graph t ∈ value q.graph t) ↔ x ∈ y at mem
      exact mem.symm.trans (representative_member filter p q).symm

private theorem Witness.image_constant (w : Witness height κ lower X U graph) {s a : W}
    (inside : s ∈ (C : W)) :
    (⟨s,w.classMap a⟩ₖ : W) ∈ w.classMap (Representative.constant a).graph := by
  let p := (Representative.constant a).graph
  let constant : SetTheorySemisentence 3 := “c g a. ∀ t ∈ c, !atDef g t a”
  have read (c g a : W) : constant.Evalb ![c,g,a] ↔
      ∀ x ∈ c, (⟨x,a⟩ₖ : W) ∈ g := by
    simp [constant, at_defines.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
  have fixed : w.classMap C = C := Subtype.ext (w.classMap_value C w.fixesCarrier)
  have law := (w.classMap_elementary constant ![C,p,a]).mp
    ((read C p a).mpr (Representative.constant_entry a))
  have args : w.classMap ∘ (![C,p,a] : Fin 3 → W) = ![C,w.classMap p,w.classMap a] := by
    simp [Function.comp_def, Matrix.comp_vecCons', Matrix.vec_single_eq_const, fixed]
  rw [args] at law
  exact (read C (w.classMap p) (w.classMap a)).mp law s inside

private theorem mapAt_source (X U a b : V) (entry : MapAt X U a b) : RelativeConstructible X a := by
  simp only [MapAt, ultrapowerEmbeddingDef, LogicalConnective.HomClass.map_and] at entry
  simpa [relativeConstructible_defines.iff] using entry.1

/-- Normalizing at the proper seed preserves the entire witness map. -/
theorem Witness.with_normalized_measure (w : Witness height κ lower X U graph)
    (closed : ∀ α < w.heightOrdinal.toOrdinal, α.succ < w.heightOrdinal.toOrdinal) :
    ∃ μ, Witness height κ lower X μ graph ∧
      (∀ a, a ∈ μ ↔ a ⊆ X ∧ RelativeConstructible X a ∧ ∃ b, MapAt X U a b ∧ graph ∈ b) ∧
      ∀ a b, MapAt X μ a b ↔ MapAt X U a b := by
  obtain ⟨μ, filter, measured, seed⟩ := w.normalized_seed_evaluation closed
  obtain ⟨realizes, evaluated⟩ := realizes_of_seed_evaluation seed
  let s : W := ⟨graph, w.proper⟩
  have inC : s ∈ (C : W) := w.seed_mem_carrier closed
  have agrees (a b : V) : MapAt X μ a b ↔ MapAt X U a b := by
    by_cases known : RelativeConstructible X a
    · let x : W := ⟨a, known⟩
      let r := Representative.constant x
      change MapAt X μ x.val b ↔ MapAt X U x.val b
      rw [embedding_at_eval μ x b, evaluated r.graph.val r.admissible b]
      have entry := w.image_constant (s := s) (a := x) inC
      constructor
      · intro h
        let y : W := ⟨b,h.1⟩
        have atY := (w.seedValue_iff r s y).mp h.2
        have same := (exists_unique_of_mem_function (w.image_function r) s inC).unique entry atY
        exact Eq.mp (congrArg (MapAt X U x.val) (congrArg (fun x : W => x.val) same)) (w.classMap_at x)
      · intro h
        have same := w.classMap_value x h
        exact same ▸ And.intro (w.classMap x).property ((w.seedValue_iff r s (w.classMap x)).mpr entry)
    · exact ⟨fun h => (known (mapAt_source X μ a b h)).elim, fun h => (known (mapAt_source X U a b h)).elim⟩
  have restrict (D T g : V) (before : Restricts X U D T g) : Restricts X μ D T g :=
    ⟨before.1, fun a ha b => (before.2 a ha b).trans (agrees a b).symm⟩
  have stages := (stage_graphs X μ).mpr fun a ha => by
    obtain ⟨b, g, hb, atB, level, existing, sat⟩ := (stage_graphs X U).mp w.stages a ha
    exact ⟨b, g, hb, (agrees _ _).mpr atB, (agrees _ _).mpr level, restrict _ _ _ existing, sat⟩
  exact ⟨μ, ⟨w.even, w.criticalOrdinal, w.below, w.lowerLevel, w.carrier,
    (constructibleUltrafilter_eval X μ).mpr filter, realizes, (agrees _ _).mpr w.fixesCarrier,
    (agrees _ _).mpr w.fixesHeight, fun h => w.movesCritical ((agrees _ _).mp h),
    fun a ha => (agrees _ _).mpr (w.fixesBelow a ha), restrict _ _ _ w.restriction, w.proper, stages⟩,
    measured, agrees⟩

end OpenTuring.Theory.I0
