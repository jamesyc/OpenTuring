module
public import OpenTuring.SetTheory.Rank.FoundationLimitClosure

/-! Tagged subsets of a limit rank encode pairs of points of its successor. -/
@[expose] public section

namespace OpenTuring.SetTheory.RankStage

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def taggedPair (left right A B : V) : V :=
  repl (fun x => ⟨left, x⟩ₖ) (by definability) A ∪ repl (fun x => ⟨right, x⟩ₖ) (by definability) B

theorem mem_taggedPair {left right A B q : V} :
    q ∈ taggedPair left right A B ↔ (∃ a ∈ A, q = ⟨left, a⟩ₖ) ∨ (∃ b ∈ B, q = ⟨right, b⟩ₖ) := by
  simp only [taggedPair, mem_union_iff, repl_spec]

theorem taggedPair_injective {left right A B C D : V} (disjoint : left ≠ right)
    (same : taggedPair left right A B = taggedPair left right C D) : A = C ∧ B = D := by
  have first {aTag bTag A B C D : V} (different : aTag ≠ bTag)
      (eq : taggedPair aTag bTag A B = taggedPair aTag bTag C D) : A ⊆ C := by
    intro a ha
    have entry : (⟨aTag, a⟩ₖ : V) ∈ taggedPair aTag bTag C D :=
      eq ▸ mem_taggedPair.mpr (.inl ⟨a, ha, rfl⟩)
    rcases mem_taggedPair.mp entry with ⟨c, hc, matching⟩ | ⟨_, _, conflict⟩
    · exact (kpair_inj matching).2.symm ▸ hc
    · exact (different (kpair_inj conflict).1).elim
  have swap (a b : V) : taggedPair left right a b = taggedPair right left b a := by
    unfold taggedPair
    exact union_comm _ _
  have swapped := (swap A B).symm.trans (same.trans (swap C D))
  exact ⟨subset_antisymm (first disjoint same) (first disjoint same.symm),
    subset_antisymm (first disjoint.symm swapped) (first disjoint.symm swapped.symm)⟩

/-- Store two subsets of the limit rank as one subset of that rank.
Both tagged parts consist of ordered pairs in the lower rank. -/
theorem taggedPair_rank (γ : Ordinal V) (closed : ∀ β < γ, β.succ < γ) {left right A B : V}
    (leftIn : left ∈ cumulativeLevel (γ : V)) (rightIn : right ∈ cumulativeLevel (γ : V))
    (aIn : A ∈ cumulativeLevel (γ.succ : V)) (bIn : B ∈ cumulativeLevel (γ.succ : V)) :
    taggedPair left right A B ∈ cumulativeLevel (γ.succ : V) := by
  rw [OpenTuring.SetTheory.Rank.level_succ, mem_power_iff] at aIn bIn ⊢
  intro p hp
  rcases mem_taggedPair.mp hp with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · exact kpair_mem_level closed leftIn (aIn a ha)
  · exact kpair_mem_level closed rightIn (bIn b hb)

theorem taggedPair_definable (left right : V) : ℒₛₑₜ-function₂[V] (taggedPair left right) := by
  let describes (out A B : V) := ∀ q, q ∈ out ↔
    (∃ a ∈ A, q = (⟨left, a⟩ₖ : V)) ∨ (∃ b ∈ B, q = (⟨right, b⟩ₖ : V))
  have graph : ℒₛₑₜ-relation₃[V] describes := by unfold describes; definability
  exact graph.of_iff fun v => ⟨fun eq q => eq.symm ▸ mem_taggedPair,
    fun reads => mem_ext_iff.mpr fun q => (reads q).trans mem_taggedPair.symm⟩

/-- Code a relation on the carrier by a subset of the carrier, so its
code belongs to the double-successor rank on which the embedding acts. -/
noncomputable def encodedRelation (X left right R : V) : V :=
  sep X (fun q => ∃ a b : V, (⟨a, b⟩ₖ : V) ∈ R ∧ q = taggedPair left right a b) (by
    let := taggedPair_definable left right
    definability)

theorem encodedRelation_subset (X left right R : V) : encodedRelation X left right R ⊆ X :=
  fun _ inside => (mem_sep_iff.mp inside).1

theorem encodedRelation_reads {X left right R a b : V} (disjoint : left ≠ right)
    (codeIn : taggedPair left right a b ∈ X) :
    taggedPair left right a b ∈ encodedRelation X left right R ↔ (⟨a, b⟩ₖ : V) ∈ R := by
  rw [encodedRelation, mem_sep_iff]
  constructor
  · rintro ⟨_, x, y, related, eq⟩
    obtain ⟨rfl, rfl⟩ := taggedPair_injective disjoint eq
    exact related
  · exact fun related => ⟨codeIn, a, b, related, rfl⟩

def taggedPairDef : SetTheorySemisentence 5 :=
  “q left right A B. ∀ t, t ∈ q ↔ (∃ a ∈ A, !kpair.dfn t left a) ∨ (∃ b ∈ B, !kpair.dfn t right b)”

theorem taggedPair_defines :
    DefinedFunction (fun v : Fin 4 → V => taggedPair (v 0) (v 1) (v 2) (v 3)) taggedPairDef := by
  refine .mk fun v => ?_
  change taggedPairDef.Evalb v ↔ v 0 = taggedPair (v 1) (v 2) (v 3) (v 4)
  rw [mem_ext_iff]
  simp [taggedPairDef, mem_taggedPair, kpair.defined.iff, Matrix.comp_vecCons', Function.comp_def,
    Matrix.vec_single_eq_const]

end OpenTuring.SetTheory.RankStage
