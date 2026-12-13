module
public import OpenTuring.SetTheory.Rank.FoundationEmbedding
public import OpenTuring.SetTheory.Rank.FoundationLimitClosure
public import OpenTuring.SetTheory.Classes.FoundationSatisfactionRestriction
public import OpenTuring.SetTheory.Recursion.FoundationGraphIteration

/-! The elementary map represented by a set-coded rank graph. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

namespace OpenTuring.SetTheory.Rank

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def graphMap {D g : V} (fn : g ∈ D ^ D) (a : StagePoint D) : StagePoint D :=
  ⟨value g a.val, (mem_of_mem_functions fn (value_edge fn a.property)).2⟩

theorem graphMap_entry {D g : V} (fn : g ∈ D ^ D) (a : StagePoint D) :
    ⟨a.val, (graphMap fn a).val⟩ₖ ∈ g := value_edge fn a.property

theorem graphMap_entry_iff {D g : V} (fn : g ∈ D ^ D) (x y : StagePoint D) :
    ⟨x.val, y.val⟩ₖ ∈ g ↔ y = graphMap fn x := by
  let := IsFunction.of_mem fn
  exact ⟨fun entry => Subtype.ext (IsFunction.unique entry (graphMap_entry fn x)),
    fun eq => eq.symm ▸ graphMap_entry fn x⟩

theorem graphMap_elementary {D g : V} (fn : g ∈ D ^ D)
    (elementary : PreservesSatisfaction D D g) {n : Nat} (φ : SetTheorySemisentence n)
    (args : Fin n → StagePoint D) : φ.Evalb args ↔ φ.Evalb (graphMap fn ∘ args) :=
  elementary.eval_iff φ args (graphMap fn ∘ args) fun i => graphMap_entry fn (args i)

private def topDef : SetTheorySemisentence 1 := “X. ∀ a, ∀ x ∈ a, x ∈ X”

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem stage_top_read {D : V} (transitive : IsTransitive D) (X : StagePoint D) :
    topDef.Evalb ![X] ↔ ∀ x ∈ D, x ⊆ X.val := by
  simp [topDef, subset_def]
  constructor
  · intro h x hx y hy
    exact h x hx y (transitive.transitive x hx y hy) hy
  · intro h x hx y _ hy
    exact h x hx y hy

/-- In a powerset rank the preceding level is the unique maximal set
by inclusion, and is therefore fixed by an elementary self-map. -/
theorem graphMap_fixes_previous_level (γ : Ordinal V) {g : V}
    (fn : g ∈ cumulativeLevel γ.succ.succ.val ^ cumulativeLevel γ.succ.succ.val)
    (elementary : PreservesSatisfaction (cumulativeLevel γ.succ.succ.val) (cumulativeLevel γ.succ.succ.val) g) :
    let X := cumulativeLevel γ.succ.val
    ∀ h : X ∈ cumulativeLevel γ.succ.succ.val, graphMap fn ⟨X, h⟩ = ⟨X, h⟩ := by
  dsimp only
  intro h
  let X := cumulativeLevel γ.succ.val
  let D := cumulativeLevel γ.succ.succ.val
  let p : StagePoint D := ⟨X, h⟩
  let q := graphMap fn p
  have power : D = ℘ X := OpenTuring.SetTheory.Rank.level_succ γ.succ
  have transitive : IsTransitive D := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  have top : topDef.Evalb ![p] := (stage_top_read transitive p).mpr fun x hx =>
    mem_power_iff.mp (power ▸ hx)
  have mapped : topDef.Evalb ![q] := by
    have result := (graphMap_elementary fn elementary topDef ![p]).mp top
    simpa [Matrix.vec_single_eq_const, Function.comp_def, q] using result
  have qLarger : X ⊆ q.val := (stage_top_read transitive q).mp mapped X h
  have qSmaller : q.val ⊆ X := mem_power_iff.mp (power ▸ q.property)
  exact Subtype.ext (subset_antisymm qSmaller qLarger)

private def unionDef : SetTheorySemisentence 2 := “W X. ∀ x, x ∈ W ↔ ∃ y ∈ X, x ∈ y”

private theorem stage_union_read {D : V} (transitive : IsTransitive D) (W X : StagePoint D) :
    unionDef.Evalb ![W, X] ↔ W.val = ⋃ˢ X.val := by
  have law : unionDef.Evalb ![W, X] ↔ ∀ x : StagePoint D, x.val ∈ W.val ↔
      ∃ y : StagePoint D, y.val ∈ X.val ∧ x.val ∈ y.val := by
    simp [unionDef, -Subtype.forall, -Subtype.exists]
    rfl
  rw [law]
  constructor
  · intro h
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      let a : StagePoint D := ⟨x, transitive.transitive W.val W.property x hx⟩
      obtain ⟨y, hy, hxy⟩ := (h a).mp hx
      exact mem_sUnion_iff.mpr ⟨y.val, hy, hxy⟩
    · intro hx
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      have yD := transitive.transitive X.val X.property y hy
      let a : StagePoint D := ⟨x, transitive.transitive y yD x hxy⟩
      exact (h a).mpr ⟨⟨y,yD⟩, hy, hxy⟩
  · intro eq x
    rw [eq, mem_sUnion_iff]
    exact ⟨fun ⟨y, hy, hxy⟩ => ⟨⟨y, transitive.transitive X.val X.property y hy⟩, hy, hxy⟩,
      fun ⟨y, hy, hxy⟩ => ⟨y.val, hy, hxy⟩⟩

theorem graphMap_fixes_union {D g : V} (transitive : IsTransitive D)
    (fn : g ∈ D ^ D) (elementary : PreservesSatisfaction D D g)
    (W X : StagePoint D) (union : W.val = ⋃ˢ X.val) (fixed : graphMap fn X = X) :
    graphMap fn W = W := by
  have eval := (graphMap_elementary fn elementary unionDef ![W, X]).mp
    ((stage_union_read transitive W X).mpr union)
  have arguments : graphMap fn ∘ (![W,X] : Fin 2 → StagePoint D) = ![graphMap fn W, X] := by
    simp [Function.comp_def, Matrix.comp_vecCons', Matrix.vec_single_eq_const, fixed]
  rw [arguments] at eval
  exact Subtype.ext (((stage_union_read transitive _ X).mp eval).trans union.symm)

theorem union_powerset (X : V) : ⋃ˢ ℘ X = X := by
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro h
    obtain ⟨y, hy, entry⟩ := mem_sUnion_iff.mp h
    exact mem_power_iff.mp hy x entry
  · intro hx
    have single : ({x} : V) ⊆ X := fun z hz => (mem_singleton_iff.mp hz).symm ▸ hx
    exact mem_sUnion_iff.mpr ⟨{x}, mem_power_iff.mpr single, by simp⟩

/-- The lower-rank restriction of a rank map is available as a seed
inside its fixed carrier. -/
theorem rank_map_seed (γ : Ordinal V) (closed : ∀ α < γ, α.succ < γ) {g : V}
    (fn : g ∈ cumulativeLevel γ.succ.succ.val ^ cumulativeLevel γ.succ.succ.val)
    (elementary : PreservesSatisfaction (cumulativeLevel γ.succ.succ.val) (cumulativeLevel γ.succ.succ.val) g) :
    let W := cumulativeLevel γ.val
    let X := cumulativeLevel γ.succ.val
    ∃ seed ∈ X, seed ∈ W ^ W ∧ PreservesSatisfaction W W seed ∧
      ∀ x ∈ W, ∀ y, ⟨x, y⟩ₖ ∈ seed ↔ ⟨x, y⟩ₖ ∈ g := by
  dsimp only
  let W := cumulativeLevel γ.val
  let X := cumulativeLevel γ.succ.val
  let D := cumulativeLevel γ.succ.succ.val
  have power : D = ℘ X := OpenTuring.SetTheory.Rank.level_succ γ.succ
  have inD : W ∈ D := power.symm ▸ mem_power_iff.mpr (cumulativeLevel_mono (le_of_lt γ.lt_succ))
  have carrierIn : X ∈ D := power.symm ▸ mem_power_iff.mpr (subset_refl _)
  let p : StagePoint D := ⟨X, carrierIn⟩
  let q : StagePoint D := ⟨W, inD⟩
  have union : q.val = ⋃ˢ p.val := by
    change W = ⋃ˢ X
    rw [show X = ℘ W from OpenTuring.SetTheory.Rank.level_succ γ, union_powerset]
  have trans := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  have pFix : graphMap fn p = p := graphMap_fixes_previous_level γ fn elementary carrierIn
  have qFix := graphMap_fixes_union trans fn elementary q p union pFix
  have edge : ⟨W, W⟩ₖ ∈ g := by
    have read := graphMap_entry fn q
    rwa [qFix] at read
  obtain ⟨h, valid, lookup, internal⟩ :=
    fixed_transitive_restriction fn elementary trans trans (OpenTuring.SetTheory.Rank.level_transitive γ) inD edge
  have seedIn : h ∈ X := by
    rw [show X = ℘ W from OpenTuring.SetTheory.Rank.level_succ γ]
    apply mem_power_iff.mpr
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function valid z hz)
    exact kpair_mem_level closed ha hb
  exact ⟨h, seedIn, valid, internal, lookup⟩

end OpenTuring.SetTheory.Rank
