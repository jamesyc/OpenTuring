module
public import OpenTuring.SetTheory.Classes.FoundationElementarity
public import OpenTuring.SetTheory.Rank.FoundationSemantics

/-! The first-order assertion of an elementary self-embedding at a double-successor rank. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

namespace OpenTuring.SetTheory.Rank

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes

/-- Kuratowski pairing given by a condition on all members of the pair. -/
def pairFormula : SetTheorySemisentence 3 :=
  “p x y. ∀ s, s ∈ p ↔ x ∈ s ∧ (∀ a ∈ s, a = x ∨ a = y)”

def edgeFormula : SetTheorySemisentence 3 := “r x y. ∃ p ∈ r, !pairFormula p x y”

def mapDef : SetTheorySemisentence 2 :=
  “g D. (∀ p ∈ g, ∀ s ∈ p, ∀ x ∈ s, x ∈ D) ∧
    (∀ x ∈ D, ∃! y, ∃ p ∈ g, !kpair.dfn p x y)”

def codedElementaryDef : SetTheorySemisentence 2 :=
  “D j. !mapDef j D ∧ !preservesSatisfactionDef D D j”

def rankEmbeddingSentence : SetTheorySentence :=
  “∃ γ D j, !IsOrdinal.dfn γ ∧ (∃ a b, !succ.dfn a γ ∧ !succ.dfn b a ∧ !cumulativeLevelDef D b) ∧
    !codedElementaryDef D j ∧ ∃ p ∈ D, ¬!edgeFormula j p p”

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem mem_pair_iff (x y s : V) :
    s ∈ ⟨x, y⟩ₖ ↔ x ∈ s ∧ ∀ a ∈ s, a = x ∨ a = y := by
  simp only [kpair, mem_insert, mem_singleton_iff]
  constructor
  · rintro (rfl | rfl) <;> simp
  · rintro ⟨contains, bounded⟩
    by_cases hasY : y ∈ s
    · right
      apply mem_ext_iff.mpr
      intro a
      simpa using ⟨bounded a, fun h : a = x ∨ a = y => h.elim (· ▸ contains) (· ▸ hasY)⟩
    · left
      apply mem_ext_iff.mpr
      intro a
      simp only [mem_singleton_iff]
      exact ⟨fun h => (bounded a h).resolve_right (fun eq => hasY (eq ▸ h)), (· ▸ contains)⟩

theorem pair_defines :
    Defined (fun v : Fin 3 → V => v 0 = ⟨v 1, v 2⟩ₖ) pairFormula :=
  .mk fun v => by simp [pairFormula, mem_ext_iff, mem_pair_iff]

theorem edge_defines :
    Defined (fun v : Fin 3 → V => ⟨v 1, v 2⟩ₖ ∈ v 0) edgeFormula :=
  .mk fun v => by simp [edgeFormula, pair_defines.iff]

theorem codedElementary_eval_of_function {D j : V} (graph : j ∈ D ^ D)
    (preserves : PreservesSatisfaction D D j) : codedElementaryDef.Evalb ![D, j] := by
  have bounded : ∀ p ∈ j, ∀ s ∈ p, ∀ x ∈ s, x ∈ D := by
    intro p hp s hs x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function graph p hp)
    have h := (mem_pair_iff a b s).mp hs
    exact (h.2 x hx).elim (· ▸ ha) (· ▸ hb)
  simp [codedElementaryDef, mapDef, kpair.defined.iff, preservesSatisfaction_defines.iff,
    preserves]
  exact ⟨bounded, fun x hx => exists_unique_of_mem_function graph x hx⟩

/-- Discard entries that are not ordered pairs. The resulting graph has the
same lookup relation and therefore preserves the same satisfaction predicate. -/
theorem codedElementary_function {D j : V} (h : codedElementaryDef.Evalb ![D, j]) :
    ∃ g ∈ D ^ D, (∀ x y, ⟨x, y⟩ₖ ∈ g ↔ ⟨x, y⟩ₖ ∈ j) ∧ PreservesSatisfaction D D g := by
  have read : (∀ p ∈ j, ∀ s ∈ p, ∀ x ∈ s, x ∈ D) ∧
      (∀ x ∈ D, ∃! y, ⟨x, y⟩ₖ ∈ j) ∧ PreservesSatisfaction D D j := by
    have read' : ((∀ p ∈ j, ∀ s ∈ p, ∀ x ∈ s, x ∈ D) ∧
        (∀ x ∈ D, ∃! y, ⟨x, y⟩ₖ ∈ j)) ∧ PreservesSatisfaction D D j := by
      simpa [codedElementaryDef, mapDef, kpair.defined.iff, preservesSatisfaction_defines.iff] using h
    exact ⟨read'.1.1, read'.1.2, read'.2⟩
  let g := j ∩ (D ×ˢ D)
  have entry (x y : V) : ⟨x, y⟩ₖ ∈ g ↔ ⟨x, y⟩ₖ ∈ j := by
    refine ⟨fun h => (mem_inter_iff.mp h).1, fun pair => ?_⟩
    have middle : ({x, y} : V) ∈ ⟨x, y⟩ₖ := by simp [kpair]
    have hx := read.1 _ pair _ middle x (by simp)
    have hy := read.1 _ pair _ middle y (by simp)
    exact mem_inter_iff.mpr ⟨pair, mem_prod_iff.mpr ⟨x, hx, y, hy, rfl⟩⟩
  refine ⟨g, mem_function.intro (fun _ h => (mem_inter_iff.mp h).2) ?_, entry, ?_⟩
  · intro x hx
    simpa only [entry] using read.2.1 x hx
  · intro word wf i inside args tuple images readG
    exact read.2.2 word wf i inside args tuple images
      ⟨readG.sequence, readG.length, fun k hk => (entry _ _).mp (readG.each k hk)⟩

attribute [local irreducible] codedElementaryDef cumulativeLevel

private theorem rankEmbedding_read :
    V↓[ℒₛₑₜ] ⊧ rankEmbeddingSentence ↔
      ∃ γ : V, IsOrdinal γ ∧ ∃ j,
        codedElementaryDef.Evalb ![cumulativeLevel (succ (succ γ)), j] ∧
          ∃ p ∈ cumulativeLevel (succ (succ γ)), ⟨p, p⟩ₖ ∉ j := by
  simp [rankEmbeddingSentence, models_iff, IsOrdinal.defined.iff, succ.defined.iff,
    cumulativeLevel_defines.iff, edge_defines.iff, Matrix.vec_single_eq_const,
    Matrix.comp_vecCons', Function.comp_def]

theorem models_rank_embedding_of_function (γ : Ordinal V) {j : V}
    (graph : j ∈ cumulativeLevel (γ.succ.succ : V) ^ cumulativeLevel (γ.succ.succ : V))
    (preserves : PreservesSatisfaction (cumulativeLevel (γ.succ.succ : V)) (cumulativeLevel (γ.succ.succ : V)) j)
    (moved : ∃ p ∈ cumulativeLevel (γ.succ.succ : V), ⟨p, p⟩ₖ ∉ j) :
    V↓[ℒₛₑₜ] ⊧ rankEmbeddingSentence := by
  apply rankEmbedding_read.mpr
  exact ⟨γ, γ.ordinal, j, codedElementary_eval_of_function graph preserves, moved⟩

theorem models_rank_embedding_iff :
    V↓[ℒₛₑₜ] ⊧ rankEmbeddingSentence ↔
      ∃ (γ : Ordinal V), let D := cumulativeLevel (γ.succ.succ : V)
        ∃ j ∈ D ^ D, PreservesSatisfaction D D j ∧ ∃ p ∈ D, ⟨p, p⟩ₖ ∉ j := by
  constructor
  · intro h
    obtain ⟨γ, ordinal, raw, code, p, inside, moved⟩ := rankEmbedding_read.mp h
    obtain ⟨j, fn, entry, preserves⟩ := codedElementary_function code
    exact ⟨ordinal.toOrdinal, j, fn, preserves, p, inside, fun hp => moved ((entry p p).mp hp)⟩
  · rintro ⟨γ, j, fn, preserves, moved⟩
    exact models_rank_embedding_of_function γ fn preserves moved

end OpenTuring.SetTheory.Rank
