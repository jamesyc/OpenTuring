module
public import OpenTuring.Theory.I0.UltrapowerSemantics
public import OpenTuring.SetTheory.Recursion.FoundationSequences

/-! Realize the local-collapse presentation from a definable evaluation. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Rank (boundedCollection_of_zf)
open OpenTuring.SetTheory.Recursion (functionFromRelation)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Rank OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem admissible_definable (X : V) : ℒₛₑₜ-predicate[V] (Admissible X) :=
  ⟨(Rew.embSubsts (![&X, #0] : Fin 2 → SetTheorySemiterm V 1)) ▹ constructibleFunctionDef,
    fun e => by simp [Admissible, Matrix.comp_vecCons', Matrix.vec_single_eq_const, Function.comp_def]⟩

/-- A total and surjective evaluation of admissible functions agreeing
with equality and membership modulo the measure. -/
structure SeedEvaluation (X μ : V) (evaluate : V → V → Prop) : Prop where
  defined : ℒₛₑₜ-relation[V] evaluate
  total : ∀ f, Admissible X f → ∃! y, RelativeConstructible X y ∧ evaluate f y
  onto : ∀ y, RelativeConstructible X y → ∃ f, Admissible X f ∧ evaluate f y
  compares : ∀ {f g x y}, Admissible X f → Admissible X g →
    RelativeConstructible X x → RelativeConstructible X y → evaluate f x → evaluate g y →
    (x = y ↔ CodeEqual μ f g) ∧ (x ∈ y ↔ CodeMember μ f g)

private theorem class_tc {X y : V} (known : RelativeConstructible X y) :
    ∀ z ∈ TransitiveClosure.transClosure ({y} : V), RelativeConstructible X z := by
  let T := TransitiveClosure.transClosure ({y} : V)
  let : ℒₛₑₜ-relation[V] RelativeConstructible := (relativeConstructible_defines (V := V)).to_definable
  let keep := sep T (RelativeConstructible X)
    (DefinableRel.comp (P := RelativeConstructible) (DefinableFunction.const X) (DefinableFunction.projection 0))
  have trans : IsTransitive keep := by
    constructor
    intro a ha b hb
    obtain ⟨inT, classA⟩ := mem_sep_iff.mp ha
    exact mem_sep_iff.mpr ⟨TransitiveClosure.isTransitive_transClosure.transitive a inT b hb, class_mem classA hb⟩
  have image : keep = T :=
    TransitiveClosure.eq_transClosure_of_subset_subset
      (fun z hz => mem_sep_iff.mpr ⟨TransitiveClosure.self_subset_transClosure z hz,
        (mem_singleton_iff.mp hz).symm ▸ known⟩)
      (fun z hz => (mem_sep_iff.mp hz).1) trans
  intro z hz
  change z ∈ T at hz
  exact (mem_sep_iff.mp (image.symm ▸ hz)).2

private theorem SeedEvaluation.has_local {X μ : V} {evaluate : V → V → Prop}
    (e : SeedEvaluation X μ evaluate) {f y : V}
    (admissible : Admissible X f) (known : RelativeConstructible X y) (value : evaluate f y) :
    ValueAt X μ f y := by
  let T := TransitiveClosure.transClosure ({y} : V)
  have transitive : IsTransitive T := TransitiveClosure.isTransitive_transClosure
  have tClass (z : V) (hz : z ∈ T) : RelativeConstructible X z := class_tc known z hz
  have yIn : y ∈ T := TransitiveClosure.self_subset_transClosure y (by simp)
  let R (b a : V) := Admissible X a ∧ evaluate a b
  have read : ℒₛₑₜ-relation[V] R := by
    have eligible := admissible_definable X
    have evaluateDef := e.defined
    unfold R
    definability
  obtain ⟨pool, collect⟩ := boundedCollection_of_zf R read T
  have bounded : (ℒₛₑₜ).Definable (fun v : Fin 2 → V => v 0 ∈ T) :=
    DefinableRel.comp (P := Membership.mem) (DefinableFunction.const T) (DefinableFunction.projection 0)
  let codes := sep (insert f pool) (fun a => ∃ b ∈ T, R b a) (Definable.exs (bounded.and read))
  have inCodes (a : V) : a ∈ codes ↔ a ∈ insert f pool ∧ ∃ b ∈ T, R b a := mem_sep_iff
  have covers (b : V) (hb : b ∈ T) : ∃ a ∈ codes, R b a := by
    obtain ⟨a, inPool, reads⟩ := collect b hb (e.onto b (tClass b hb))
    exact ⟨a, (inCodes a).mpr ⟨mem_insert.mpr (.inr inPool), b, hb, reads⟩, reads⟩
  have fIn : f ∈ codes := (inCodes f).mpr ⟨mem_insert.mpr (.inl rfl), y, yIn, admissible, value⟩
  have localValue (a : V) (ha : a ∈ codes) : ∃! b, b ∈ T ∧ R b a := by
    obtain ⟨_, b, hb, eligible, reads⟩ := (inCodes a).mp ha
    refine ⟨b, ⟨hb, eligible, reads⟩, fun d hd =>
      (e.total a eligible).unique ⟨tClass d hd.1, hd.2.2⟩ ⟨tClass b hb, reads⟩⟩
  obtain ⟨g, fn, edge⟩ := functionFromRelation (read.retraction ![1, 0]) localValue
  refine (ultrapower_value_eval X μ f y).mpr
    ⟨codes, T, g, fIn, (edge f y).mpr ⟨fIn, yIn, admissible, value⟩, transitive, fn, ?_, ?_, ?_, ?_⟩
  · apply mem_ext_iff.mpr
    intro b
    constructor
    · intro h
      obtain ⟨a, atB⟩ := mem_range_iff.mp h
      exact (mem_of_mem_functions fn atB).2
    · intro hb
      obtain ⟨a, ha, atB⟩ := covers b hb
      exact mem_range_of_kpair_mem ((edge a b).mpr ⟨ha, hb, atB⟩)
  · intro a ha
    obtain ⟨_, _, _, eligible, _⟩ := (inCodes a).mp ha
    exact eligible
  · intro a _ b _ x z atX atZ
    obtain ⟨_, xIn, aOK, xValue⟩ := (edge a x).mp atX
    obtain ⟨_, zIn, bOK, zValue⟩ := (edge b z).mp atZ
    exact e.compares aOK bOK (tClass x xIn) (tClass z zIn) xValue zValue
  · intro b hb a eligible member
    obtain ⟨z, zLocated, _⟩ := localValue b hb
    obtain ⟨x, xKnown, xValue⟩ := (e.total a eligible).exists
    have inside := (e.compares eligible zLocated.2.1 xKnown (tClass z zLocated.1) xValue zLocated.2.2).2.mpr member
    have xIn := transitive.transitive z zLocated.1 x inside
    obtain ⟨r, hr, rEligible, rValue⟩ := covers x xIn
    exact ⟨r, hr, (e.compares eligible rEligible xKnown xKnown xValue rValue).1.mp rfl⟩

private theorem SeedEvaluation.chart_agrees {X μ : V} {evaluate : V → V → Prop}
    (e : SeedEvaluation X μ evaluate) {codes values graph : V} (chart : LocalCollapse X μ codes values graph) :
    ∀ x ∈ values, ∀ a y, ⟨a, x⟩ₖ ∈ graph → RelativeConstructible X y → evaluate a y → x = y := by
  classical
  let Bad (x : V) := ∃ a y, ⟨a, x⟩ₖ ∈ graph ∧ RelativeConstructible X y ∧ evaluate a y ∧ x ≠ y
  have badDef : ℒₛₑₜ-predicate[V] Bad := by
    have classDef := (relativeConstructible_defines (V := V)).to_definable
    have evaluateDef := e.defined
    unfold Bad
    definability
  let bad := sep values Bad badDef
  have step (x : V) (hx : x ∈ values)
      (before : ∀ t ∈ x, t ∉ bad)
      (a y : V) (entry : ⟨a,x⟩ₖ ∈ graph) (known : RelativeConstructible X y) (result : evaluate a y) :
      x = y := by
    have aIn := (mem_of_mem_functions chart.function entry).1
    have aOK := chart.admissible a aIn
    have agree (t : V) (ht : t ∈ x) (b z : V) (edge : ⟨b,t⟩ₖ ∈ graph)
        (zKnown : RelativeConstructible X z) (zResult : evaluate b z) : t = z := by
      by_contra h
      exact before t ht (mem_sep_iff.mpr ⟨chart.transitive.transitive x hx t ht, b, z, edge, zKnown, zResult, h⟩)
    apply mem_ext_iff.mpr
    intro t
    constructor
    · intro ht
      have present : t ∈ range graph := chart.onto.symm ▸ chart.transitive.transitive x hx t ht
      obtain ⟨b, edge⟩ := mem_range_iff.mp present
      have bIn := (mem_of_mem_functions chart.function edge).1
      have bOK := chart.admissible b bIn
      obtain ⟨z, zKnown, zResult⟩ := (e.total b bOK).exists
      have modMem := (chart.respects b bIn a aIn t x edge entry).2.mp ht
      have inY := (e.compares bOK aOK zKnown known zResult result).2.mpr modMem
      exact (agree t ht b z edge zKnown zResult).symm ▸ inY
    · intro ht
      have tKnown := class_mem known ht
      obtain ⟨f, fOK, fResult⟩ := e.onto t tKnown
      have modMem := (e.compares fOK aOK tKnown known fResult result).2.mp ht
      obtain ⟨b, bIn, eq⟩ := chart.closed a aIn f fOK modMem
      have bOK := chart.admissible b bIn
      obtain ⟨z, zKnown, zResult⟩ := (e.total b bOK).exists
      have same := (e.compares fOK bOK tKnown zKnown fResult zResult).1.mpr eq
      obtain ⟨s, _, edge⟩ := exists_of_mem_function chart.function b bIn
      have hMem := (e.compares bOK aOK zKnown known zResult result).2.mp (same ▸ ht)
      have hit := (chart.respects b bIn a aIn s x edge entry).2.mpr hMem
      exact (same.trans (agree s hit b z edge zKnown zResult).symm).symm ▸ hit
  intro x hx a y entry known result
  by_contra h
  have : IsNonempty bad := ⟨x, mem_sep_iff.mpr ⟨hx, a, y, entry, known, result, h⟩⟩
  obtain ⟨t, ht, minimal⟩ := foundation bad
  obtain ⟨tIn, b, z, edge, present, eval, fails⟩ := mem_sep_iff.mp ht
  exact fails (step t tIn (fun u hu huBad => minimal u huBad hu) b z edge present eval)

/-- Derive the precise first-order ultrapower axiom from a definable seed
evaluation, and identify every local chart value with the evaluation. -/
theorem realizes_of_seed_evaluation {X μ : V} {evaluate : V → V → Prop} (e : SeedEvaluation X μ evaluate) :
    realizesUltrapowerDef.Evalb ![X, μ] ∧
      ∀ f, Admissible X f → ∀ y, ValueAt X μ f y ↔ RelativeConstructible X y ∧ evaluate f y := by
  have reading (f : V) (hf : Admissible X f) (y : V) :
      ValueAt X μ f y ↔ RelativeConstructible X y ∧ evaluate f y := by
    constructor
    · intro recognized
      obtain ⟨codes, values, g, _, entry, chart⟩ := (ultrapower_value_eval X μ f y).mp recognized
      obtain ⟨z, known, computed⟩ := (e.total f hf).exists
      exact (e.chart_agrees chart y (mem_of_mem_functions chart.function entry).2 f z entry known computed).symm ▸
        And.intro known computed
    · rintro ⟨known, computed⟩
      exact e.has_local hf known computed
  refine ⟨(realizes_ultrapower_eval X μ).mpr ⟨?_, ?_, ?_⟩, reading⟩
  · intro f hf
    obtain ⟨y, value, unique⟩ := e.total f hf
    exact ⟨y, ⟨value.1, (reading f hf y).mpr value⟩, fun z hz => unique z ((reading f hf z).mp hz.2)⟩
  · intro y known
    obtain ⟨f, hf, compute⟩ := e.onto y known
    exact ⟨f, hf, (reading f hf y).mpr ⟨known, compute⟩⟩
  · intro f g hf hg x y hx hy
    obtain ⟨xKnown, xValue⟩ := (reading f hf x).mp hx
    obtain ⟨yKnown, yValue⟩ := (reading g hg y).mp hy
    exact ⟨xKnown, yKnown, e.compares hf hg xKnown yKnown xValue yValue⟩

end OpenTuring.Theory.I0
