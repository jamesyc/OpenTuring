module
public import OpenTuring.SetTheory.Choice.OrdinalCover
public import OpenTuring.SetTheory.Graphs.DefinableGraphs
public import OpenTuring.SetTheory.Collapse.OrdinalOrder

public section

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Graphs

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Collapse (productListing productListing_spec productListingDef productListing_defines)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A set that absorbs its square also enumerates the product of any
two of its surjective images. -/
theorem paired_surjection {C A B d f g : V} (decode : d ∈ (C ×ˢ C) ^ C) (onto : range d = C ×ˢ C)
    (first : f ∈ A ^ C) (firstOnto : range f = A) (second : g ∈ B ^ C) (secondOnto : range g = B) :
    ∃ h ∈ (A ×ˢ B) ^ C, range h = A ×ˢ B := by
  let output (p : V) := (⟨value f (kpair.π₁ p), value g (kpair.π₂ p)⟩ₖ : V)
  have defined : ℒₛₑₜ-function₁[V] output := by unfold output; definability
  have bounded (p : V) (inside : p ∈ C ×ˢ C) : output p ∈ A ×ˢ B := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp inside
    have xIn : value f x ∈ A := firstOnto ▸ value_mem_range first hx
    have yIn : value g y ∈ B := secondOnto ▸ value_mem_range second hy
    simpa only [output, kpair.π₁_kpair, kpair.π₂_kpair, kpair_mem_iff] using And.intro xIn yIn
  let p := functionGraphOver (C ×ˢ C) output defined
  have fn : p ∈ (A ×ˢ B) ^ (C ×ˢ C) := functionGraphOver_function _ _ output defined bounded
  have pOnto : range p = A ×ˢ B := by
    apply mem_ext_iff.mpr
    intro z
    constructor
    · intro hz
      obtain ⟨x, edge⟩ := mem_range_iff.mp hz
      exact (mem_of_mem_functions fn edge).2
    · intro hz
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hz
      obtain ⟨x, atX⟩ := mem_range_iff.mp (firstOnto.symm ▸ ha)
      obtain ⟨y, atY⟩ := mem_range_iff.mp (secondOnto.symm ▸ hb)
      letI := IsFunction.of_mem first
      letI := IsFunction.of_mem second
      apply mem_range_of_kpair_mem
      exact (functionGraphOver_apply _ output defined (⟨x, y⟩ₖ : V) (⟨a, b⟩ₖ : V)).mpr
        ⟨mem_prod_iff.mpr ⟨x, (mem_of_mem_functions first atX).1, y, (mem_of_mem_functions second atY).1, rfl⟩,
          by simp only [output, kpair.π₁_kpair, kpair.π₂_kpair, value_of_entry atX, value_of_entry atY]⟩
  exact ⟨compose d p, compose_function decode fn, compose_onto fn onto pOnto⟩

noncomputable def coverComposeCode (p f : V) : V := ⟨kpair.π₁ p, compose (kpair.π₂ p) f⟩ₖ

def coverComposeCodeDef : SetTheorySemisentence 3 :=
  “out p f. ∃ len g h, !kpair.π₁.dfn len p ∧ !kpair.π₂.dfn g p ∧ !composeDef h g f ∧ !kpair.dfn out len h”

theorem coverComposeCode_defines : ℒₛₑₜ-function₂[V] (coverComposeCode : V → V → V) via coverComposeCodeDef :=
  .mk fun v => by simp [coverComposeCodeDef, coverComposeCode, kpair.π₁.defined.iff, kpair.π₂.defined.iff,
    compose_defines.iff, kpair.defined.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem coverComposeCode_spec {C A B p f : V} (first : CoverCode C A p) (graph : f ∈ B ^ A)
    (onto : range f = B) : CoverCode C B (coverComposeCode p f) := by
  simp only [CoverCode, coverComposeCode, kpair.π₁_kpair, kpair.π₂_kpair]
  exact ⟨first.1, compose_function first.2.1 graph, compose_onto graph first.2.2 onto⟩

private noncomputable def coverProjectionCode (F : V → V) (defined : ℒₛₑₜ-function₁[V] F) (C h : V) : V :=
  ⟨h, functionGraphOver (C ×ˢ h) F defined⟩ₖ

private def projectionGraphDef (project : SetTheorySemisentence 2) : SetTheorySemisentence 3 :=
  “g C h. ∃ inputs, !prod.dfn inputs C h ∧ ∀ r, r ∈ g ↔ ∃ p ∈ inputs, ∃ x,
    !project x p ∧ !kpair.dfn r p x”

private theorem projectionGraph_defines {F : V → V} {project : SetTheorySemisentence 2}
    (defined : ℒₛₑₜ-function₁[V] F via project) :
    ℒₛₑₜ-function₂[V] (fun C h => functionGraphOver (C ×ˢ h) F defined.to_definable) via projectionGraphDef project := by
  refine .mk fun v => ?_
  change (projectionGraphDef project).Evalb v ↔ v 0 = functionGraphOver (v 1 ×ˢ v 2) F defined.to_definable
  rw [mem_ext_iff]
  simp [projectionGraphDef, prod.defined.iff, kpair.defined.iff, defined.iff, mem_functionGraphOver,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

private def coverProjectionDef (project : SetTheorySemisentence 2) : SetTheorySemisentence 3 :=
  “out C h. ∃ g, !(projectionGraphDef project) g C h ∧ !kpair.dfn out h g”

private theorem coverProjection_defines {F : V → V} {project : SetTheorySemisentence 2}
    (defined : ℒₛₑₜ-function₁[V] F via project) :
    ℒₛₑₜ-function₂[V] (coverProjectionCode F defined.to_definable) via coverProjectionDef project :=
  .mk fun v => by simp [coverProjectionDef, coverProjectionCode, (projectionGraph_defines defined).iff,
    kpair.defined.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

noncomputable def coverOrdinalCode (C h : V) : V :=
  coverProjectionCode kpair.π₂ kpair.π₂.defined.to_definable C h

def coverOrdinalCodeDef : SetTheorySemisentence 3 := coverProjectionDef kpair.π₂.dfn

theorem coverOrdinalCode_defines : ℒₛₑₜ-function₂[V] (coverOrdinalCode : V → V → V) via coverOrdinalCodeDef :=
  coverProjection_defines kpair.π₂.defined

theorem coverOrdinalCode_spec (C : V) (nonempty : IsNonempty C) (α : Ordinal V) :
    CoverCode C (α : V) (coverOrdinalCode C (α : V)) := by
  let g := functionGraphOver (C ×ˢ (α : V)) kpair.π₂ kpair.π₂.defined.to_definable
  have fn : g ∈ (α : V) ^ (C ×ˢ (α : V)) := by
    apply functionGraphOver_function
    rintro p hp
    obtain ⟨c, hc, i, hi, rfl⟩ := mem_prod_iff.mp hp
    simpa using hi
  change CoverCode C (α : V) (⟨(α : V), g⟩ₖ : V)
  simp only [CoverCode, kpair.π₁_kpair, kpair.π₂_kpair]
  refine ⟨α.ordinal, fn, mem_ext_iff.mpr fun i => ?_⟩
  constructor
  · intro hi
    obtain ⟨c, edge⟩ := mem_range_iff.mp hi
    exact (mem_of_mem_functions fn edge).2
  · intro hi
    obtain ⟨c, hc⟩ := nonempty.nonempty
    exact mem_range_of_kpair_mem ((functionGraphOver_apply _ kpair.π₂ kpair.π₂.defined.to_definable ⟨c, i⟩ₖ i).mpr
      ⟨mem_prod_iff.mpr ⟨c, hc, i, hi, rfl⟩, by simp⟩)

theorem _root_.OpenTuring.SetTheory.Choice.OrdinalCover.ordinal (C : V) (nonempty : IsNonempty C) (α : Ordinal V) : OrdinalCover C (α : V) :=
  (coverOrdinalCode_spec C nonempty α).cover

noncomputable def coverSelfCode (C : V) : V :=
  coverProjectionCode kpair.π₁ kpair.π₁.defined.to_definable C 1

def coverSelfCodeDef : SetTheorySemisentence 2 :=
  “out C. ∃ zero one, !isEmpty zero ∧ !succ.dfn one zero ∧ !(coverProjectionDef kpair.π₁.dfn) out C one”

theorem coverSelfCode_defines : ℒₛₑₜ-function₁[V] (coverSelfCode : V → V) via coverSelfCodeDef := by
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty, SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  have project := coverProjection_defines (kpair.π₁.defined (V := V))
  exact .mk fun v => by simp [coverSelfCodeDef, coverSelfCode, project.iff, empty.iff, succ.defined.iff,
    (show SetTheory.succ (∅ : V) = 1 from rfl), Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem coverSelfCode_spec (C : V) : CoverCode C C (coverSelfCode C) := by
  let α := (⊥ : Ordinal V).succ
  let F (p : V) := kpair.π₁ p
  have defined : ℒₛₑₜ-function₁[V] F := inferInstanceAs (ℒₛₑₜ-function₁[V] kpair.π₁)
  let g := functionGraphOver (C ×ˢ (α : V)) F defined
  have fn : g ∈ C ^ (C ×ˢ (α : V)) := by
    apply functionGraphOver_function
    rintro p hp
    obtain ⟨c, hc, i, hi, rfl⟩ := mem_prod_iff.mp hp
    simpa [F] using hc
  change CoverCode C C (⟨(α : V), g⟩ₖ : V)
  simp only [CoverCode, kpair.π₁_kpair, kpair.π₂_kpair]
  refine ⟨α.ordinal, fn, mem_ext_iff.mpr fun c => ?_⟩
  constructor
  · intro hc
    obtain ⟨source, edge⟩ := mem_range_iff.mp hc
    exact (mem_of_mem_functions fn edge).2
  · intro hc
    have zero : (0 : V) ∈ (α : V) := by
      change (0 : V) ∈ SetTheory.succ (∅ : V)
      simpa [zero_def] using mem_succ_self (∅ : V)
    exact mem_range_of_kpair_mem ((functionGraphOver_apply _ F defined ⟨c, (0 : V)⟩ₖ c).mpr
      ⟨mem_prod_iff.mpr ⟨c, hc, 0, zero, rfl⟩, by simp [F]⟩)

theorem _root_.OpenTuring.SetTheory.Choice.OrdinalCover.carrier (C : V) : OrdinalCover C C := (coverSelfCode_spec C).cover

private noncomputable def baseCoverValue (C p : V) : V := by
  classical
  exact if kpair.π₂ p = 0 then kpair.π₁ p else C

private def baseCoverValueDef : SetTheorySemisentence 3 :=
  “x C p. ∃ n a, !kpair.π₂.dfn n p ∧ !kpair.π₁.dfn a p ∧
    ((!isEmpty n ∧ x = a) ∨ (¬!isEmpty n ∧ x = C))”

private theorem baseCoverValue_defines : ℒₛₑₜ-function₂[V] (baseCoverValue : V → V → V) via baseCoverValueDef := by
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty, SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  exact .mk fun v => by
    change baseCoverValueDef.Evalb v ↔ v 0 = baseCoverValue (v 1) (v 2)
    by_cases zero : kpair.π₂ (v 2) = (0 : V)
    · rw [baseCoverValue, ite_eq_left zero]
      have shape : kpair.π₂ (v 2) = ∅ := by simpa only [zero_def] using zero
      simp [baseCoverValueDef, shape, empty.iff, kpair.π₁.defined.iff, kpair.π₂.defined.iff,
        Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
    · rw [baseCoverValue, ite_eq_right zero]
      have shape : kpair.π₂ (v 2) ≠ ∅ := by simpa only [zero_def] using zero
      have populated := ne_empty_iff_isNonempty.mp shape
      simp [baseCoverValueDef, shape, populated, empty.iff, kpair.π₁.defined.iff, kpair.π₂.defined.iff,
        Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- A fixed two-column chart enumerates a carrier together with the carrier itself. -/
noncomputable def coverBaseCode (C : V) : V :=
  ⟨(2 : V), functionGraphOver (C ×ˢ (2 : V)) (baseCoverValue C)
    (parameter_function_definable baseCoverValue baseCoverValue_defines.to_definable C)⟩ₖ

def coverBaseCodeDef : SetTheorySemisentence 2 :=
  “out C. ∃ z one two inputs g, !isEmpty z ∧ !succ.dfn one z ∧ !succ.dfn two one ∧ !prod.dfn inputs C two ∧
    !kpair.dfn out two g ∧ ∀ r, r ∈ g ↔ ∃ p ∈ inputs, ∃ x, !baseCoverValueDef x C p ∧ !kpair.dfn r p x”

theorem coverBaseCode_defines : ℒₛₑₜ-function₁[V] (coverBaseCode : V → V) via coverBaseCodeDef := by
  have empty : Defined (fun v : Fin 1 → V => v 0 = ∅) isEmpty :=
    .mk fun v => by simpa [isEmpty, SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := v 0))
  have tags : SetTheory.succ (SetTheory.succ (∅ : V)) = (2 : V) := rfl
  refine .mk fun v => ?_
  simp [coverBaseCodeDef, coverBaseCode, empty.iff, succ.defined.iff, tags, prod.defined.iff,
    baseCoverValue_defines.iff, kpair.defined.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
  constructor
  · rintro ⟨g, same, reads⟩
    rw [same]
    congr 1
    exact mem_ext_iff.mpr fun r => (reads r).trans (mem_functionGraphOver _ _ _ r).symm
  · intro equal
    exact ⟨_, equal, fun r => mem_functionGraphOver _ _ _ r⟩

theorem coverBaseCode_spec (C : V) (populated : IsNonempty C) : CoverCode C (insert C C) (coverBaseCode C) := by
  let F := baseCoverValue C
  let defined := parameter_function_definable baseCoverValue baseCoverValue_defines.to_definable C
  let g := functionGraphOver (C ×ˢ (2 : V)) F defined
  have zeroIn : (0 : V) ∈ (2 : V) := mem_succ_iff.mpr (.inr zero_mem_one)
  have oneIn : (1 : V) ∈ (2 : V) := mem_succ_self (1 : V)
  have fn : g ∈ insert C C ^ (C ×ˢ (2 : V)) := by
    apply functionGraphOver_function
    rintro p hp
    obtain ⟨c, hc, n, _, rfl⟩ := mem_prod_iff.mp hp
    by_cases zero : n = (0 : V)
    · exact (show F (⟨c,n⟩ₖ : V) = c by simp [F, baseCoverValue, zero]).symm ▸ mem_insert.mpr (.inr hc)
    · exact (show F (⟨c,n⟩ₖ : V) = C by simp [F, baseCoverValue, zero]).symm ▸ mem_insert.mpr (.inl rfl)
  change CoverCode C (insert C C) (⟨(2 : V),g⟩ₖ : V)
  simp only [CoverCode, kpair.π₁_kpair, kpair.π₂_kpair]
  refine ⟨IsOrdinal.nat (ofNat_mem_ω 2), fn, mem_ext_iff.mpr fun y => ?_⟩
  constructor
  · intro found
    obtain ⟨_, entry⟩ := mem_range_iff.mp found
    exact (mem_of_mem_functions fn entry).2
  · intro member
    rcases mem_insert.mp member with eq | hy
    · subst y
      obtain ⟨c, hc⟩ := populated.nonempty
      exact mem_range_of_kpair_mem ((functionGraphOver_apply _ F defined ⟨c,(1 : V)⟩ₖ C).mpr
        ⟨mem_prod_iff.mpr ⟨c, hc, 1, oneIn, rfl⟩, by simp [F, baseCoverValue, SetTheory.one_ne_zero]⟩)
    · exact mem_range_of_kpair_mem ((functionGraphOver_apply _ F defined ⟨y,(0 : V)⟩ₖ y).mpr
        ⟨mem_prod_iff.mpr ⟨y, hy, 0, zeroIn, rfl⟩, by simp [F, baseCoverValue]⟩)

private noncomputable def coverProductValue (param p : V) : V :=
  let cp := value (kpair.π₁ param) (kpair.π₁ p)
  let op := value (kpair.π₁ (kpair.π₂ param)) (kpair.π₂ p)
  let f := kpair.π₁ (kpair.π₂ (kpair.π₂ param))
  let g := kpair.π₂ (kpair.π₂ (kpair.π₂ param))
  ⟨value f ⟨kpair.π₁ cp, kpair.π₁ op⟩ₖ, value g ⟨kpair.π₂ cp, kpair.π₂ op⟩ₖ⟩ₖ

private def coverProductValueDef : SetTheorySemisentence 3 :=
  “out param p. ∃ d tail e graphs f g c i cp op c₁ c₂ i₁ i₂ left right x y,
    !kpair.π₁.dfn d param ∧ !kpair.π₂.dfn tail param ∧ !kpair.π₁.dfn e tail ∧ !kpair.π₂.dfn graphs tail ∧
    !kpair.π₁.dfn f graphs ∧ !kpair.π₂.dfn g graphs ∧ !kpair.π₁.dfn c p ∧ !kpair.π₂.dfn i p ∧
    !value.dfn cp d c ∧ !value.dfn op e i ∧ !kpair.π₁.dfn c₁ cp ∧ !kpair.π₂.dfn c₂ cp ∧
    !kpair.π₁.dfn i₁ op ∧ !kpair.π₂.dfn i₂ op ∧ !kpair.dfn left c₁ i₁ ∧ !kpair.dfn right c₂ i₂ ∧
    !value.dfn x f left ∧ !value.dfn y g right ∧ !kpair.dfn out x y”

private theorem coverProductValue_defines : ℒₛₑₜ-function₂[V] (coverProductValue : V → V → V) via coverProductValueDef :=
  .mk fun v => by simp [coverProductValueDef, coverProductValue, kpair.π₁.defined.iff, kpair.π₂.defined.iff,
    value.defined.iff, kpair.defined.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

private theorem coverProductValue_definable : ℒₛₑₜ-function₂[V] (coverProductValue : V → V → V) :=
  coverProductValue_defines.to_definable

noncomputable def coverProductCode (C decode first second : V) : V :=
  let listing := productListing (kpair.π₁ first ×ˢ kpair.π₁ second)
  let length := kpair.π₁ listing
  let data : V := ⟨decode, kpair.π₂ listing, kpair.π₂ first, kpair.π₂ second⟩ₖ
  ⟨length, parameterGraph coverProductValue coverProductValue_definable (C ×ˢ length) data⟩ₖ

def coverProductCodeDef : SetTheorySemisentence 5 :=
  “out C decode first second. ∃ a b indices listing len enum f g two rest param inputs graph,
    !kpair.π₁.dfn a first ∧ !kpair.π₁.dfn b second ∧ !prod.dfn indices a b ∧ !productListingDef listing indices ∧
    !kpair.π₁.dfn len listing ∧ !kpair.π₂.dfn enum listing ∧ !kpair.π₂.dfn f first ∧ !kpair.π₂.dfn g second ∧
    !kpair.dfn two f g ∧ !kpair.dfn rest enum two ∧ !kpair.dfn param decode rest ∧ !prod.dfn inputs C len ∧
    !(parameterGraphDef coverProductValueDef) graph inputs param ∧ !kpair.dfn out len graph”

theorem coverProductCode_defines : ℒₛₑₜ-function₄[V] (coverProductCode : V → V → V → V → V) via coverProductCodeDef := by
  have graph := parameterGraph_defines (coverProductValue_defines (V := V))
  exact .mk fun v => by simp [coverProductCodeDef, coverProductCode, productListing_defines.iff, prod.defined.iff,
    kpair.π₁.defined.iff, kpair.π₂.defined.iff, kpair.defined.iff, graph.iff, Matrix.comp_vecCons', Function.comp_def,
    Matrix.vec_single_eq_const]

/-- Combine two covers by pairing the carrier coordinates and the
ordinal indices independently. The product cover has a fixed code. -/
theorem coverProductCode_spec {C A B d first second : V} (decode : d ∈ (C ×ˢ C) ^ C)
    (onto : range d = C ×ˢ C) (left : CoverCode C A first) (right : CoverCode C B second) :
    CoverCode C (A ×ˢ B) (coverProductCode C d first second) := by
  let α := left.1.toOrdinal
  let β := right.1.toOrdinal
  let f := kpair.π₂ first
  let g := kpair.π₂ second
  have fn := left.2.1
  have gn := right.2.1
  have coveredA := left.2.2
  have coveredB := right.2.2
  obtain ⟨γ, e, en, ordinalPairs, listing⟩ := productListing_spec α β _ (subset_refl _)
  let data : V := ⟨d, e, f, g⟩ₖ
  let F := coverProductValue data
  let combined := parameterGraph coverProductValue coverProductValue_definable (C ×ˢ (γ : V)) data
  have code : coverProductCode C d first second = (⟨(γ : V), combined⟩ₖ : V) := by
    have read : productListing (kpair.π₁ first ×ˢ kpair.π₁ second) = (⟨(γ : V), e⟩ₖ : V) := listing
    simp only [coverProductCode, read, kpair.π₁_kpair, kpair.π₂_kpair, combined, data, f, g]
  have graph : combined ∈ (A ×ˢ B) ^ (C ×ˢ (γ : V)) := by
    apply parameterGraph_function
    intro p hp
    obtain ⟨c, hc, i, hi, rfl⟩ := mem_prod_iff.mp hp
    have left : value d c ∈ C ×ˢ C := onto ▸ value_mem_range decode hc
    have right : value e i ∈ (α : V) ×ˢ (β : V) := ordinalPairs ▸ value_mem_range en hi
    obtain ⟨c₁, hc₁, c₂, hc₂, car⟩ := mem_prod_iff.mp left
    obtain ⟨i₁, hi₁, i₂, hi₂, ord⟩ := mem_prod_iff.mp right
    have intoA : value f ⟨c₁, i₁⟩ₖ ∈ A := coveredA ▸ value_mem_range fn (mem_prod_iff.mpr ⟨c₁, hc₁, i₁, hi₁, rfl⟩)
    have intoB : value g ⟨c₂, i₂⟩ₖ ∈ B := coveredB ▸ value_mem_range gn (mem_prod_iff.mpr ⟨c₂, hc₂, i₂, hi₂, rfl⟩)
    simpa only [F, coverProductValue, data, kpair.π₁_kpair, kpair.π₂_kpair, car, ord] using
      (mem_prod_iff.mpr ⟨_, intoA, _, intoB, rfl⟩ : (⟨value f ⟨c₁, i₁⟩ₖ, value g ⟨c₂, i₂⟩ₖ⟩ₖ : V) ∈ A ×ˢ B)
  rw [code, CoverCode, kpair.π₁_kpair, kpair.π₂_kpair]
  refine ⟨γ.ordinal, graph, mem_ext_iff.mpr fun p => ?_⟩
  constructor
  · intro found
    obtain ⟨q, rec⟩ := mem_range_iff.mp found
    exact (mem_of_mem_functions graph rec).2
  · intro found
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp found
    obtain ⟨s, sa⟩ := mem_range_iff.mp (coveredA.symm ▸ ha)
    obtain ⟨t, tb⟩ := mem_range_iff.mp (coveredB.symm ▸ hb)
    obtain ⟨c₁, hc₁, i₁, hi₁, rfl⟩ := mem_prod_iff.mp (mem_of_mem_functions fn sa).1
    obtain ⟨c₂, hc₂, i₂, hi₂, rfl⟩ := mem_prod_iff.mp (mem_of_mem_functions gn tb).1
    obtain ⟨c, cd⟩ := mem_range_iff.mp (onto.symm ▸ mem_prod_iff.mpr ⟨c₁, hc₁, c₂, hc₂, rfl⟩)
    obtain ⟨i, ie⟩ := mem_range_iff.mp (ordinalPairs.symm ▸ mem_prod_iff.mpr ⟨i₁, hi₁, i₂, hi₂, rfl⟩)
    letI : IsFunction d := IsFunction.of_mem decode
    letI : IsFunction e := IsFunction.of_mem en
    letI : IsFunction f := IsFunction.of_mem fn
    letI : IsFunction g := IsFunction.of_mem gn
    have inside : (⟨c, i⟩ₖ : V) ∈ C ×ˢ (γ : V) := mem_prod_iff.mpr
      ⟨c, (mem_of_mem_functions decode cd).1, i, (mem_of_mem_functions en ie).1, rfl⟩
    have fa : value f (⟨c₁, i₁⟩ₖ : V) = a := value_of_entry (show (⟨⟨c₁, i₁⟩ₖ, a⟩ₖ : V) ∈ f from sa)
    have gb : value g (⟨c₂, i₂⟩ₖ : V) = b := value_of_entry (show (⟨⟨c₂, i₂⟩ₖ, b⟩ₖ : V) ∈ g from tb)
    exact mem_range_of_kpair_mem ((parameterGraph_apply coverProductValue coverProductValue_definable _ data _ _).mpr
      ⟨inside, by simp only [coverProductValue, data, kpair.π₁_kpair, kpair.π₂_kpair,
        value_of_entry cd, value_of_entry ie, fa, gb]⟩)

@[expose] noncomputable def indexedSet (F i : V) : V := kpair.π₁ (value F i)
@[expose] noncomputable def indexedLength (F i : V) : V := kpair.π₁ (kpair.π₂ (value F i))
@[expose] noncomputable def indexedGraph (F i : V) : V := kpair.π₂ (kpair.π₂ (value F i))

noncomputable def indexedUnion (D F : V) : V := ⋃ˢ repl (indexedSet F) (by unfold indexedSet; definability) D

theorem mem_indexedUnion {D F a : V} : a ∈ indexedUnion D F ↔ ∃ i ∈ D, a ∈ indexedSet F i := by
  unfold indexedUnion
  rw [mem_sUnion_iff]
  constructor
  · rintro ⟨S, hs, ha⟩
    obtain ⟨i, hi, rfl⟩ := (repl_spec _).mp hs
    exact ⟨i, hi, ha⟩
  · rintro ⟨i, hi, ha⟩
    exact ⟨_, (repl_spec _).mpr ⟨i, hi, rfl⟩, ha⟩

def indexedUnionDef : SetTheorySemisentence 3 :=
  “out D F. ∀ a, a ∈ out ↔ ∃ i ∈ D, ∃ state segment, !value.dfn state F i ∧ !kpair.π₁.dfn segment state ∧ a ∈ segment”

theorem indexedUnion_defines : ℒₛₑₜ-function₂[V] (indexedUnion : V → V → V) via indexedUnionDef := by
  refine .mk fun v => ?_
  change indexedUnionDef.Evalb v ↔ v 0 = indexedUnion (v 1) (v 2)
  rw [mem_ext_iff]
  simp [indexedUnionDef, mem_indexedUnion, indexedSet, value.defined.iff, kpair.π₁.defined.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

private def indexedLengthDef : SetTheorySemisentence 3 :=
  “out F i. ∃ state code, !value.dfn state F i ∧ !kpair.π₂.dfn code state ∧ !kpair.π₁.dfn out code”

private theorem indexedLength_defines : ℒₛₑₜ-function₂[V] (indexedLength : V → V → V) via indexedLengthDef :=
  .mk fun v => by simp [indexedLengthDef, indexedLength, value.defined.iff, kpair.π₁.defined.iff,
    kpair.π₂.defined.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

private theorem indexedLength_definable : ℒₛₑₜ-function₂[V] (indexedLength : V → V → V) :=
  indexedLength_defines.to_definable

private noncomputable def indexedLengths (D F : V) : V := range (parameterGraph indexedLength indexedLength_definable D F)

private theorem mem_indexedLengths {D F j : V} : j ∈ indexedLengths D F ↔ ∃ i ∈ D, j = indexedLength F i := by
  unfold indexedLengths
  rw [mem_range_iff]
  exact exists_congr fun i => parameterGraph_apply indexedLength indexedLength_definable D F i j

private noncomputable def indexedSums (D F : V) : V :=
  sep (D ×ˢ ⋃ˢ indexedLengths D F) (fun p => kpair.π₂ p ∈ indexedLength F (kpair.π₁ p))
    (by unfold indexedLength; definability)

private theorem mem_indexedSums {D F p : V} : p ∈ indexedSums D F ↔
    p ∈ D ×ˢ ⋃ˢ indexedLengths D F ∧ kpair.π₂ p ∈ indexedLength F (kpair.π₁ p) := mem_sep_iff

private theorem mem_indexedSums_iff_pairs {D F p : V} : p ∈ indexedSums D F ↔
    ∃ i ∈ D, ∃ j ∈ indexedLength F i, p = (⟨i,j⟩ₖ : V) := by
  constructor
  · intro found
    obtain ⟨pool, fits⟩ := mem_indexedSums.mp found
    obtain ⟨i, hi, j, _, rfl⟩ := mem_prod_iff.mp pool
    exact ⟨i, hi, j, by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using fits, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    have inPool : j ∈ ⋃ˢ indexedLengths D F := mem_sUnion_iff.mpr ⟨_, mem_indexedLengths.mpr ⟨i, hi, rfl⟩, hj⟩
    exact mem_indexedSums.mpr ⟨mem_prod_iff.mpr ⟨i, hi, j, inPool, rfl⟩, by
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hj⟩

private def indexedSumsDef : SetTheorySemisentence 3 :=
  “out D F. ∀ p, p ∈ out ↔ ∃ i ∈ D, ∃ len j, !indexedLengthDef len F i ∧ j ∈ len ∧ !kpair.dfn p i j”

private theorem indexedSums_defines : ℒₛₑₜ-function₂[V] (indexedSums : V → V → V) via indexedSumsDef := by
  refine .mk fun v => ?_
  change indexedSumsDef.Evalb v ↔ v 0 = indexedSums (v 1) (v 2)
  rw [mem_ext_iff]
  simp [indexedSumsDef, mem_indexedSums_iff_pairs, indexedLength_defines.iff, kpair.defined.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

private noncomputable def unionCoverValue (params input : V) : V :=
  let address := value (kpair.π₂ params) (kpair.π₂ input)
  value (indexedGraph (kpair.π₁ params) (kpair.π₁ address)) (⟨kpair.π₁ input, kpair.π₂ address⟩ₖ : V)

private def unionCoverValueDef : SetTheorySemisentence 3 :=
  “out params input. ∃ family enum c t addr i j state code graph key,
    !kpair.π₁.dfn family params ∧ !kpair.π₂.dfn enum params ∧ !kpair.π₁.dfn c input ∧ !kpair.π₂.dfn t input ∧
    !value.dfn addr enum t ∧ !kpair.π₁.dfn i addr ∧ !kpair.π₂.dfn j addr ∧ !value.dfn state family i ∧
    !kpair.π₂.dfn code state ∧ !kpair.π₂.dfn graph code ∧ !kpair.dfn key c j ∧ !value.dfn out graph key”

private theorem unionCoverValue_defines : ℒₛₑₜ-function₂[V] (unionCoverValue : V → V → V) via unionCoverValueDef :=
  .mk fun v => by simp [unionCoverValueDef, unionCoverValue, indexedGraph, kpair.π₁.defined.iff,
    kpair.π₂.defined.iff, value.defined.iff, kpair.defined.iff, Matrix.comp_vecCons', Function.comp_def,
    Matrix.vec_single_eq_const]

private theorem unionCoverValue_definable : ℒₛₑₜ-function₂[V] (unionCoverValue : V → V → V) :=
  unionCoverValue_defines.to_definable

noncomputable def unionCoverCode (C D F : V) : V :=
  let listing := productListing (indexedSums D F)
  let len := kpair.π₁ listing
  ⟨len, parameterGraph unionCoverValue unionCoverValue_definable (C ×ˢ len) ⟨F, kpair.π₂ listing⟩ₖ⟩ₖ

def unionCoverCodeDef : SetTheorySemisentence 4 :=
  “out C D F. ∃ sums listing len enum params inputs graph, !indexedSumsDef sums D F ∧ !productListingDef listing sums ∧
    !kpair.π₁.dfn len listing ∧ !kpair.π₂.dfn enum listing ∧ !kpair.dfn params F enum ∧ !prod.dfn inputs C len ∧
    !(parameterGraphDef unionCoverValueDef) graph inputs params ∧ !kpair.dfn out len graph”

theorem unionCoverCode_defines : ℒₛₑₜ-function₃[V] (unionCoverCode : V → V → V → V) via unionCoverCodeDef := by
  have graph := parameterGraph_defines (unionCoverValue_defines (V := V))
  exact .mk fun v => by simp [unionCoverCodeDef, unionCoverCode, indexedSums_defines.iff,
    productListing_defines.iff, kpair.π₁.defined.iff, kpair.π₂.defined.iff, kpair.defined.iff, prod.defined.iff,
    graph.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- A family of covers supplied as a set has a single cover of its union.
The dependent sum of the ordinal index sets receives one ordinal index. -/
theorem unionCoverCode_spec {C F : V} (D : Ordinal V)
    (well : ∀ i ∈ (D : V), IsOrdinal (indexedLength F i) ∧
      indexedGraph F i ∈ (indexedSet F i) ^ (C ×ˢ indexedLength F i) ∧
      range (indexedGraph F i) = indexedSet F i) :
    CoverCode C (indexedUnion (D : V) F) (unionCoverCode C (D : V) F) := by
  let bound := ⋃ˢ indexedLengths (D : V) F
  have ordinal : IsOrdinal bound := IsOrdinal.sUnion fun a ha => by
    obtain ⟨i, hi, rfl⟩ := mem_indexedLengths.mp ha
    exact (well i hi).1
  let sums := indexedSums (D : V) F
  have indices (i j : V) : (⟨i, j⟩ₖ : V) ∈ sums ↔ i ∈ (D : V) ∧ j ∈ indexedLength F i := by
    simp only [sums, mem_indexedSums, kpair_mem_iff, kpair.π₂_kpair, kpair.π₁_kpair]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨hi, hj⟩ =>
      ⟨⟨hi, (mem_sUnion_iff.mpr ⟨_, mem_indexedLengths.mpr ⟨i, hi, rfl⟩, hj⟩)⟩, hj⟩⟩
  have covered : sums ⊆ (D : V) ×ˢ (ordinal.toOrdinal : V) := fun _ h => (mem_indexedSums.mp h).1
  obtain ⟨θ, e, enumerates, exactE, listing⟩ := productListing_spec D ordinal.toOrdinal sums covered
  let output := unionCoverValue (⟨F, e⟩ₖ : V)
  let result := parameterGraph unionCoverValue unionCoverValue_definable (C ×ˢ (θ : V)) (⟨F, e⟩ₖ : V)
  have code : unionCoverCode C (D : V) F = (⟨(θ : V), result⟩ₖ : V) := by
    have read : productListing (indexedSums (D : V) F) = (⟨(θ : V), e⟩ₖ : V) := listing
    simp only [unionCoverCode, read, kpair.π₁_kpair, kpair.π₂_kpair, result]
  have graph : result ∈ (indexedUnion (D : V) F) ^ (C ×ˢ (θ : V)) := by
    apply parameterGraph_function
    intro p hp
    obtain ⟨c, hc, t, ht, rfl⟩ := mem_prod_iff.mp hp
    have encoded : value e t ∈ sums := exactE ▸ value_mem_range enumerates ht
    obtain ⟨i, iIn, j, jIn, eq⟩ := mem_prod_iff.mp (covered _ encoded)
    have atIndex := (indices i j).mp (eq ▸ encoded)
    obtain ⟨_, localGraph, localOnto⟩ := well i iIn
    have localInput : (⟨c, j⟩ₖ : V) ∈ C ×ˢ indexedLength F i := mem_prod_iff.mpr ⟨c, hc, j, atIndex.2, rfl⟩
    apply mem_indexedUnion.mpr
    exact ⟨i, iIn, by simpa only [output, unionCoverValue, kpair.π₁_kpair, kpair.π₂_kpair, eq] using
      (localOnto ▸ value_mem_range localGraph localInput)⟩
  rw [code, CoverCode, kpair.π₁_kpair, kpair.π₂_kpair]
  refine ⟨θ.ordinal, graph, mem_ext_iff.mpr fun a => ?_⟩
  constructor
  · intro found
    obtain ⟨p, entry⟩ := mem_range_iff.mp found
    exact (mem_of_mem_functions graph entry).2
  · intro found
    obtain ⟨i, hi, ha⟩ := mem_indexedUnion.mp found
    obtain ⟨_, localGraph, localOnto⟩ := well i hi
    obtain ⟨p, entry⟩ := mem_range_iff.mp (localOnto.symm ▸ ha)
    obtain ⟨c, hc, j, hj, rfl⟩ := mem_prod_iff.mp (mem_of_mem_functions localGraph entry).1
    obtain ⟨t, atCode⟩ := mem_range_iff.mp (exactE.symm ▸ (indices i j).mpr ⟨hi, hj⟩)
    letI : IsFunction e := IsFunction.of_mem enumerates
    letI : IsFunction (indexedGraph F i) := IsFunction.of_mem localGraph
    have input : (⟨c, t⟩ₖ : V) ∈ C ×ˢ (θ : V) :=
      mem_prod_iff.mpr ⟨c, hc, t, (mem_of_mem_functions enumerates atCode).1, rfl⟩
    exact mem_range_of_kpair_mem ((parameterGraph_apply unionCoverValue unionCoverValue_definable _ (⟨F, e⟩ₖ : V) _ _).mpr
      ⟨input, by simp only [unionCoverValue, kpair.π₁_kpair, kpair.π₂_kpair, value_of_entry atCode, value_of_entry entry]⟩)

theorem _root_.OpenTuring.SetTheory.Choice.OrdinalCover.indexedUnion {C F : V} (D : Ordinal V)
    (well : ∀ i ∈ (D : V), IsOrdinal (indexedLength F i) ∧
      indexedGraph F i ∈ (indexedSet F i) ^ (C ×ˢ indexedLength F i) ∧
      range (indexedGraph F i) = indexedSet F i) : OrdinalCover C (OpenTuring.SetTheory.Graphs.indexedUnion (D : V) F) :=
  (unionCoverCode_spec D well).cover

end OpenTuring.SetTheory.Graphs
