module
public import OpenTuring.SetTheory.Collapse.Mostowski
public import OpenTuring.SetTheory.Graphs.BoundedRelation

public section

namespace OpenTuring.SetTheory.Collapse
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The transitive collapse of a well-order is an ordinal in the model. -/
theorem ordinal_collapse_of_well_order (W : V) (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R)
    (wf : InternallyWellFounded W R) (linear : ∀ a ∈ W, ∀ b ∈ W, R a b ∨ a = b ∨ R b a) :
    ∃ α : Ordinal V, ∃ g, MostowskiCollapse W R (α : V) g := by
  have irrefl (a : V) (ha : a ∈ W) : ¬R a a := by
    obtain ⟨x, inside, minimal⟩ := wf ({a} : V) (fun _ h => (mem_singleton_iff.mp h).symm ▸ ha)
      ⟨a, mem_singleton_iff.mpr rfl⟩
    rw [mem_singleton_iff.mp inside] at minimal
    exact minimal a (mem_singleton_iff.mpr rfl)
  have extensional : InternallyExtensional W R := by
    intro a ha b hb agrees
    rcases linear a ha b hb with before | same | after
    · exact (irrefl a ha ((agrees a ha).mpr before)).elim
    · exact same
    · exact (irrefl b hb ((agrees b hb).mp after)).elim
  obtain ⟨O, g, collapse⟩ := mostowski_collapse W R defined wf extensional
  have isOrdinal : IsOrdinal O := isOrdinal_iff.mpr ⟨collapse.transitive, fun x hx y hy => by
    obtain ⟨a, ax⟩ := mem_range_iff.mp (collapse.onto.symm ▸ hx)
    obtain ⟨b, by'⟩ := mem_range_iff.mp (collapse.onto.symm ▸ hy)
    have aIn := (mem_of_mem_functions collapse.function ax).1
    have bIn := (mem_of_mem_functions collapse.function by').1
    rcases linear a aIn b bIn with before | eq | after
    · exact .inl ((collapse.reflects a b x y ax by').2.mp before)
    · exact .inr (.inl ((collapse.reflects a b x y ax by').1.mp eq))
    · exact .inr (.inr ((collapse.reflects b a y x by' ax).2.mp after))⟩
  exact ⟨isOrdinal.toOrdinal, g, collapse⟩

@[expose] def OrdinalOrderCode (W E result : V) : Prop :=
  ∃ α g : V, result = ⟨α, g⟩ₖ ∧ IsOrdinal α ∧ MostowskiCollapse W (fun a b => (⟨a, b⟩ₖ : V) ∈ E) α g

private def ordinalOrderCodeDef : SetTheorySemisentence 3 :=
  “W E result. ∃ o g, !kpair.dfn result o g ∧ !IsOrdinal.dfn o ∧ !IsTransitive.dfn o ∧
    (∃ S, !function.dfn S o W ∧ g ∈ S) ∧ !range.dfn o g ∧
    ∀ a b x y, ∀ p, !kpair.dfn p a x → ∀ q, !kpair.dfn q b y → ∀ t, !kpair.dfn t a b →
      p ∈ g → q ∈ g → ((a = b ↔ x = y) ∧ (t ∈ E ↔ x ∈ y))”

private theorem ordinalOrderCode_defines : ℒₛₑₜ-relation₃[V] OrdinalOrderCode via ordinalOrderCodeDef :=
  .mk fun v => by
    simp [ordinalOrderCodeDef, OrdinalOrderCode, kpair.defined.iff, IsOrdinal.defined.iff,
      IsTransitive.defined.iff, function.defined.iff, range.defined.iff]
    constructor
    · rintro ⟨g, tag, ordinal, transitive, fn, transfer⟩
      exact ⟨range g, g, tag, ordinal, ⟨transitive, fn, rfl, transfer⟩⟩
    · rintro ⟨o, g, tag, ordinal, collapse⟩
      have onto := collapse.onto
      subst o
      exact ⟨g, tag, ordinal, collapse.transitive, collapse.function, collapse.reflects⟩

theorem ordinalOrderCode_definable : ℒₛₑₜ-relation₃[V] (OrdinalOrderCode : V → V → V → Prop) :=
  ordinalOrderCode_defines.to_definable

theorem ordinalOrderCode_unique {W E p q : V} (first : OrdinalOrderCode W E p)
    (second : OrdinalOrderCode W E q) : p = q := by
  obtain ⟨a, g, rfl, _, left⟩ := first
  obtain ⟨b, h, rfl, _, right⟩ := second
  obtain ⟨sameGraph, sameOrdinal⟩ := MostowskiCollapse.unique left.source_wellFounded left right
  rw [sameGraph, sameOrdinal]

/-- The ordinal and collapse graph of a coded well-order form a unique
first-order specified record. -/
theorem ordinalOrderCode_existsUnique (W E : V)
    (wf : InternallyWellFounded W (fun a b => (⟨a, b⟩ₖ : V) ∈ E))
    (linear : ∀ a ∈ W, ∀ b ∈ W, (⟨a, b⟩ₖ : V) ∈ E ∨ a = b ∨ (⟨b, a⟩ₖ : V) ∈ E) :
    ∃! p, OrdinalOrderCode W E p := by
  obtain ⟨α, g, collapse⟩ := ordinal_collapse_of_well_order W (fun a b => (⟨a, b⟩ₖ : V) ∈ E)
    (by definability) wf linear
  have present : OrdinalOrderCode W E (⟨(α : V), g⟩ₖ : V) := ⟨α, g, rfl, α.ordinal, collapse⟩
  exact ⟨_, present, fun _ p => ordinalOrderCode_unique p present⟩

noncomputable def reverseChart (W O g : V) : V :=
  sep (O ×ˢ W) (fun p => ∃ x a : V, p = ⟨x, a⟩ₖ ∧ (⟨a, x⟩ₖ : V) ∈ g) (by definability)

private def reverseChartDef : SetTheorySemisentence 4 :=
  “out W O g. ∀ p, p ∈ out ↔ (∃ P, !prod.dfn P O W ∧ p ∈ P) ∧
    ∃ x a q, !kpair.dfn p x a ∧ !kpair.dfn q a x ∧ q ∈ g”

private theorem reverseChart_defines : ℒₛₑₜ-function₃[V] (reverseChart : V → V → V → V) via reverseChartDef :=
  .mk fun v => by
    have rhs (p : V) : p ∈ reverseChart (v 1) (v 2) (v 3) ↔
        p ∈ v 2 ×ˢ v 1 ∧ ∃ x a, p = (⟨x, a⟩ₖ : V) ∧ (⟨a, x⟩ₖ : V) ∈ v 3 := mem_sep_iff
    simp [reverseChartDef, mem_ext_iff (x := v 0), prod.defined.iff, kpair.defined.iff, rhs]

theorem reverseChart_definable : ℒₛₑₜ-function₃[V] (reverseChart : V → V → V → V) :=
  reverseChart_defines.to_definable

theorem MostowskiCollapse.reverseChart_mem_iff {W O g : V} {R : V → V → Prop}
    (collapse : MostowskiCollapse W R O g) (x a : V) :
    (⟨x, a⟩ₖ : V) ∈ reverseChart W O g ↔ (⟨a, x⟩ₖ : V) ∈ g := by
  change (⟨x, a⟩ₖ : V) ∈ OpenTuring.SetTheory.Collapse.reverseChart W O g ↔ _
  rw [OpenTuring.SetTheory.Collapse.reverseChart, mem_sep_iff]
  constructor
  · rintro ⟨_, x', a', shape, hit⟩
    obtain ⟨rfl, rfl⟩ := kpair_inj shape
    exact hit
  · intro hit
    obtain ⟨ha, hx⟩ := mem_of_mem_functions collapse.function hit
    exact ⟨mem_prod_iff.mpr ⟨x, hx, a, ha, rfl⟩, x, a, rfl, hit⟩

theorem MostowskiCollapse.reverseChart {W O g : V} {R : V → V → Prop}
    (collapse : MostowskiCollapse W R O g) :
    reverseChart W O g ∈ W ^ O ∧ range (reverseChart W O g) = W := by
  let reverse := OpenTuring.SetTheory.Collapse.reverseChart W O g
  have reads := collapse.reverseChart_mem_iff
  have total : reverse ∈ W ^ O := by
    apply mem_function.intro (fun _ hp => (mem_sep_iff.mp hp).1)
    intro x hx
    obtain ⟨a, edge⟩ := mem_range_iff.mp (collapse.onto.symm ▸ hx)
    exact ⟨a, (reads x a).mpr edge, fun b other =>
      (collapse.reflects b a x x ((reads x b).mp other) edge).1.mpr rfl⟩
  refine ⟨total, mem_ext_iff.mpr fun a => ?_⟩
  constructor
  · intro present
    obtain ⟨x, hit⟩ := mem_range_iff.mp present
    exact (mem_of_mem_functions total hit).2
  · intro aIn
    obtain ⟨x, _, edge⟩ := exists_of_mem_function collapse.function a aIn
    exact mem_range_of_kpair_mem ((reads x a).mpr edge)

private def OrderResult (W E p : V) : Prop := OrdinalOrderCode W E p ∨ ((¬∃ t, OrdinalOrderCode W E t) ∧ p = ∅)

private theorem orderResult_existsUnique (W E : V) : ∃! p, OrderResult W E p := by
  by_cases existsCode : ∃ p, OrdinalOrderCode W E p
  · obtain ⟨p, hp⟩ := existsCode
    exact ⟨p, .inl hp, fun _ h => ordinalOrderCode_unique (h.resolve_right fun no => no.1 ⟨p, hp⟩) hp⟩
  · have none (p : V) : ¬OrdinalOrderCode W E p := fun hp => existsCode ⟨p, hp⟩
    simp [OrderResult, none, existsUnique_eq]

noncomputable def chooseOrder (W E : V) : V := Classical.choose! (orderResult_existsUnique W E)

private def chooseOrderDef : SetTheorySemisentence 3 :=
  “out W E. !ordinalOrderCodeDef W E out ∨ ((¬∃ p, !ordinalOrderCodeDef W E p) ∧ !isEmpty out)”

private theorem chooseOrder_defines : ℒₛₑₜ-function₂[V] (chooseOrder : V → V → V) via chooseOrderDef := by
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty, SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  refine .mk fun v => ?_
  have reads : v 0 = chooseOrder (v 1) (v 2) ↔ OrderResult (v 1) (v 2) (v 0) :=
    Classical.choose!_eq_iff_right (orderResult_existsUnique (v 1) (v 2))
  simpa [chooseOrderDef, ordinalOrderCode_defines.iff, empty.iff, OrderResult,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const] using reads.symm

theorem chooseOrder_definable : ℒₛₑₜ-function₂[V] (chooseOrder : V → V → V) :=
  chooseOrder_defines.to_definable

theorem chooseOrder_spec (W E : V) (wf : InternallyWellFounded W (fun a b => (⟨a,b⟩ₖ : V) ∈ E))
    (linear : ∀ a ∈ W, ∀ b ∈ W, (⟨a,b⟩ₖ : V) ∈ E ∨ a = b ∨ (⟨b,a⟩ₖ : V) ∈ E) :
    OrdinalOrderCode W E (chooseOrder W E) := by
  obtain ⟨p,valid,_⟩ := ordinalOrderCode_existsUnique W E wf linear
  have same : p = chooseOrder W E := (Classical.choose!_eq_iff_right (orderResult_existsUnique W E)).mpr (.inl valid)
  exact same ▸ valid

noncomputable def canonicalListing (W E : V) : V :=
  let p := chooseOrder W E
  ⟨kpair.π₁ p, reverseChart W (kpair.π₁ p) (kpair.π₂ p)⟩ₖ

private def canonicalListingDef : SetTheorySemisentence 3 :=
  “out W E. ∃ order len graph rev, !chooseOrderDef order W E ∧ !kpair.π₁.dfn len order ∧
    !kpair.π₂.dfn graph order ∧ !reverseChartDef rev W len graph ∧ !kpair.dfn out len rev”

private theorem canonicalListing_defines : ℒₛₑₜ-function₂[V] (canonicalListing : V → V → V) via canonicalListingDef :=
  .mk fun v => by simp [canonicalListingDef, canonicalListing, chooseOrder_defines.iff, kpair.π₁.defined.iff,
    kpair.π₂.defined.iff, reverseChart_defines.iff, kpair.defined.iff, Matrix.comp_vecCons', Function.comp_def,
    Matrix.vec_single_eq_const]

theorem canonicalListing_definable : ℒₛₑₜ-function₂[V] (canonicalListing : V → V → V) :=
  canonicalListing_defines.to_definable

theorem canonicalListing_spec (W E : V) (wf : InternallyWellFounded W (fun a b => (⟨a, b⟩ₖ : V) ∈ E))
    (linear : ∀ a ∈ W, ∀ b ∈ W, (⟨a, b⟩ₖ : V) ∈ E ∨ a = b ∨ (⟨b, a⟩ₖ : V) ∈ E) :
    ∃ α : Ordinal V, ∃ g ∈ W ^ (α : V), range g = W ∧ canonicalListing W E = ⟨(α : V), g⟩ₖ := by
  obtain ⟨O, f, reads, ordinal, actual⟩ := chooseOrder_spec W E wf linear
  obtain ⟨fn, onto⟩ := actual.reverseChart
  exact ⟨ordinal.toOrdinal, reverseChart W O f, fn, onto, by simp [canonicalListing, reads]⟩

private theorem boundedRelationGraph_definable (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R) :
    ℒₛₑₜ-function₂[V] (fun A B => OpenTuring.SetTheory.Graphs.boundedRelationGraph A B R defined) := by
  let reads (out A B : V) := ∀ p, p ∈ out ↔ p ∈ A ×ˢ B ∧ ∃ x y, p = (⟨x, y⟩ₖ : V) ∧ R x y
  have encoded : ℒₛₑₜ-relation₃[V] reads := by unfold reads; definability
  exact encoded.of_iff fun v => by
    change v 0 = OpenTuring.SetTheory.Graphs.boundedRelationGraph (v 1) (v 2) R defined ↔ reads (v 0) (v 1) (v 2)
    simpa only [reads, OpenTuring.SetTheory.Graphs.mem_boundedRelationGraph] using
      (mem_ext_iff (x := v 0) (y := OpenTuring.SetTheory.Graphs.boundedRelationGraph (v 1) (v 2) R defined))

noncomputable def canonicalEnumeration (W : V) (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R) : V :=
  canonicalListing W (OpenTuring.SetTheory.Graphs.boundedRelationGraph W W R defined)

private def boundedRelationGraphDef (r : SetTheorySemisentence 2) : SetTheorySemisentence 3 :=
  “out A B. ∃ inputs, !prod.dfn inputs A B ∧ ∀ p,
    p ∈ out ↔ p ∈ inputs ∧ ∃ x y, !kpair.dfn p x y ∧ !r x y”

private theorem boundedRelationGraph_defines {R : V → V → Prop} {r : SetTheorySemisentence 2}
    (defined : ℒₛₑₜ-relation[V] R via r) :
    ℒₛₑₜ-function₂[V] (fun A B => OpenTuring.SetTheory.Graphs.boundedRelationGraph A B R defined.to_definable) via boundedRelationGraphDef r := by
  refine .mk fun v => ?_
  change (boundedRelationGraphDef r).Evalb v ↔
    v 0 = OpenTuring.SetTheory.Graphs.boundedRelationGraph (v 1) (v 2) R defined.to_definable
  rw [mem_ext_iff]
  simp [boundedRelationGraphDef, defined.iff, prod.defined.iff, kpair.defined.iff,
    OpenTuring.SetTheory.Graphs.mem_boundedRelationGraph, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

def canonicalEnumerationDef (r : SetTheorySemisentence 2) : SetTheorySemisentence 2 :=
  “out W. ∃ E, !(boundedRelationGraphDef r) E W W ∧ !canonicalListingDef out W E”

theorem canonicalEnumeration_defines {R : V → V → Prop} {r : SetTheorySemisentence 2}
    (defined : ℒₛₑₜ-relation[V] R via r) :
    ℒₛₑₜ-function₁[V] (fun W => canonicalEnumeration W R defined.to_definable) via canonicalEnumerationDef r := by
  have graph := boundedRelationGraph_defines defined
  exact .mk fun v => by simp [canonicalEnumerationDef, canonicalEnumeration, graph.iff, canonicalListing_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem canonicalEnumeration_definable (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R) :
    ℒₛₑₜ-function₁[V] (fun W => canonicalEnumeration W R defined) := by
  have listing := canonicalListing_definable (V := V)
  letI := boundedRelationGraph_definable R defined
  letI := listing
  have diag : ℒₛₑₜ-function₁[V] (fun W => OpenTuring.SetTheory.Graphs.boundedRelationGraph W W R defined) :=
    Language.DefinableFunction₂.comp (F := fun A B => OpenTuring.SetTheory.Graphs.boundedRelationGraph A B R defined)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 0)
  exact Language.DefinableFunction₂.comp (F := canonicalListing) (Language.DefinableFunction.projection 0) diag

theorem canonicalEnumeration_spec (W : V) (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R)
    (wf : InternallyWellFounded W R) (linear : ∀ a ∈ W, ∀ b ∈ W, R a b ∨ a = b ∨ R b a) :
    ∃ α : Ordinal V, ∃ g ∈ W ^ (α : V), range g = W ∧ canonicalEnumeration W R defined = ⟨(α : V), g⟩ₖ := by
  let E := OpenTuring.SetTheory.Graphs.boundedRelationGraph W W R defined
  have reads (a b : V) (ha : a ∈ W) (hb : b ∈ W) : (⟨a, b⟩ₖ : V) ∈ E ↔ R a b := by
    simp [E, OpenTuring.SetTheory.Graphs.boundedRelationGraph_reads, ha, hb]
  apply canonicalListing_spec W E
  · intro A bounded inhabited
    obtain ⟨a, ha, least⟩ := wf A bounded inhabited
    exact ⟨a, ha, fun b hb h => least b hb ((reads b a (bounded b hb) (bounded a ha)).mp h)⟩
  · intro a ha b hb
    exact (linear a ha b hb).imp (reads a b ha hb).mpr (Or.imp id (reads b a hb ha).mpr)

/-- A set well-ordered in the model has an ordinal enumeration in that
model. The same internal collapse handles nonstandard models. -/
theorem ordinal_enumeration_of_well_order (W : V) (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R)
    (wf : InternallyWellFounded W R) (linear : ∀ a ∈ W, ∀ b ∈ W, R a b ∨ a = b ∨ R b a) :
    ∃ α : Ordinal V, ∃ g ∈ W ^ (α : V), range g = W := by
  obtain ⟨α, g, fn, onto, _⟩ := canonicalEnumeration_spec W R defined wf linear
  exact ⟨α, g, fn, onto⟩

def LexPair (p q : V) : Prop :=
  ∃ a b c d : V, p = ⟨a, b⟩ₖ ∧ q = ⟨c, d⟩ₖ ∧ (a ∈ c ∨ a = c ∧ b ∈ d)

theorem lex_pair_eval (a b c d : V) :
    LexPair (⟨a, b⟩ₖ : V) ⟨c, d⟩ₖ ↔ a ∈ c ∨ a = c ∧ b ∈ d := by
  simp [LexPair, kpair_iff]

private def lexPairDef : SetTheorySemisentence 2 :=
  “p q. ∃ a b c d, !kpair.dfn p a b ∧ !kpair.dfn q c d ∧ (a ∈ c ∨ a = c ∧ b ∈ d)”

private theorem lexPair_defines : ℒₛₑₜ-relation[V] (LexPair : V → V → Prop) via lexPairDef :=
  .mk fun v => by simp [lexPairDef, LexPair, kpair.defined.iff, Matrix.comp_vecCons', Function.comp_def,
    Matrix.vec_single_eq_const]

theorem lexPair_definable : ℒₛₑₜ-relation[V] (LexPair : V → V → Prop) := lexPair_defines.to_definable

noncomputable def productListing (A : V) : V := canonicalEnumeration A LexPair lexPair_definable

def productListingDef : SetTheorySemisentence 2 := canonicalEnumerationDef lexPairDef

theorem productListing_defines : ℒₛₑₜ-function₁[V] (productListing : V → V) via productListingDef :=
  canonicalEnumeration_defines lexPair_defines

theorem productListing_definable : ℒₛₑₜ-function₁[V] (productListing : V → V) := productListing_defines.to_definable

/-- Well-order a subset of an ordinal product by first minimizing the
left coordinate, then the right. -/
theorem product_well_order (α β : Ordinal V) (A : V) (covered : A ⊆ (α : V) ×ˢ (β : V)) :
    InternallyWellFounded A LexPair ∧ (∀ a ∈ A, ∀ b ∈ A, LexPair a b ∨ a = b ∨ LexPair b a) := by
  constructor
  · intro S included nonempty
    obtain ⟨p, inS⟩ := nonempty.nonempty
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp (covered p (included p inS))
    let first (x : V) := x ∈ (α : V) ∧ ∃ y ∈ (β : V), (⟨x, y⟩ₖ : V) ∈ S
    have firstDef : ℒₛₑₜ-predicate[V] first := by unfold first; definability
    obtain ⟨i, ⟨hi, y, hy, available⟩, leastLeft⟩ := exists_minimal first firstDef
      ⟨(IsOrdinal.of_mem ha).toOrdinal, ha, b, hb, inS⟩
    let second (z : V) := z ∈ (β : V) ∧ (⟨(i : V), z⟩ₖ : V) ∈ S
    have secondDef : ℒₛₑₜ-predicate[V] second := by unfold second; definability
    obtain ⟨j, ⟨_, found⟩, leastRight⟩ := exists_minimal second secondDef ⟨(IsOrdinal.of_mem hy).toOrdinal, hy, available⟩
    refine ⟨⟨(i : V), (j : V)⟩ₖ, found, fun q inS earlier => ?_⟩
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_prod_iff.mp (covered q (included q inS))
    rcases (lex_pair_eval c d i j).mp earlier with left | ⟨same, right⟩
    · exact not_lt_of_ge (leastLeft (IsOrdinal.of_mem hc).toOrdinal ⟨hc, d, hd, inS⟩) left
    · exact not_lt_of_ge (leastRight (IsOrdinal.of_mem hd).toOrdinal ⟨hd, same ▸ inS⟩) right
  · intro p hp q hq
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp (covered p hp)
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_prod_iff.mp (covered q hq)
    have compare {a b T : V} (ord : IsOrdinal T) (ha : a ∈ T) (hb : b ∈ T) : a ∈ b ∨ a = b ∨ b ∈ a := by
      rcases lt_trichotomy (ord.of_mem ha).toOrdinal (ord.of_mem hb).toOrdinal with before | eq | after
      · exact .inl before
      · exact .inr (.inl (congrArg Ordinal.val eq))
      · exact .inr (.inr after)
    rcases compare α.ordinal ha hc with before | eq | after
    · exact .inl ((lex_pair_eval a b c d).mpr (.inl before))
    · rcases compare β.ordinal hb hd with before | equal | after
      · exact .inl ((lex_pair_eval a b c d).mpr (.inr ⟨eq, before⟩))
      · exact .inr (.inl (by rw [eq, equal]))
      · exact .inr (.inr ((lex_pair_eval c d a b).mpr (.inr ⟨eq.symm, after⟩)))
    · exact .inr (.inr ((lex_pair_eval c d a b).mpr (.inl after)))

theorem productListing_spec (α β : Ordinal V) (A : V) (covered : A ⊆ (α : V) ×ˢ (β : V)) :
    ∃ γ : Ordinal V, ∃ g ∈ A ^ (γ : V), range g = A ∧ productListing A = ⟨(γ : V), g⟩ₖ := by
  obtain ⟨wf,linear⟩ := product_well_order α β A covered
  exact canonicalEnumeration_spec A LexPair lexPair_definable wf linear

theorem ordinal_product_subset_enumeration (α β : Ordinal V) (A : V) (covered : A ⊆ (α : V) ×ˢ (β : V)) :
    ∃ γ : Ordinal V, ∃ g ∈ A ^ (γ : V), range g = A := by
  obtain ⟨γ, g, fn, onto, _⟩ := productListing_spec α β A covered
  exact ⟨γ, g, fn, onto⟩

theorem ordinal_product_enumeration (α β : Ordinal V) :
    ∃ γ : Ordinal V, ∃ g ∈ ((α : V) ×ˢ (β : V)) ^ (γ : V), range g = (α : V) ×ˢ (β : V) :=
  ordinal_product_subset_enumeration α β _ (subset_refl _)

end OpenTuring.SetTheory.Collapse
