module
public import OpenTuring.SetTheory.Rank.FoundationSemantics

/-! Correctness of cumulative hierarchy traces inside a ZF model. -/
public section

namespace OpenTuring.SetTheory.Rank
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A graph giving at least one stage in `W` at every index below `h`.
The recurrence only constrains entries in that rectangle. -/
@[expose] def StageTrace (g h W : V) : Prop :=
  (∀ i ∈ h, ∃ a ∈ W, (⟨i, a⟩ₖ : V) ∈ g) ∧
    (∀ i ∈ h, ∀ a ∈ W, (⟨i, a⟩ₖ : V) ∈ g → ∀ z,
      z ∈ a ↔ ∃ k ∈ i, ∃ b ∈ W, (⟨k, b⟩ₖ : V) ∈ g ∧ z ⊆ b)

/-- Any graph of the cumulative-level function below `γ` supplies a trace. -/
theorem StageTrace.of_graph (γ : Ordinal V) {g : V}
    (spec : ∀ x y : V, ⟨x, y⟩ₖ ∈ g ↔ x ∈ (γ : V) ∧ y = cumulativeLevel x) :
    StageTrace g γ.val (cumulativeLevel γ.val) := by
  refine ⟨fun k hk => ⟨_, level_in_level γ hk, (spec _ _).mpr ⟨hk, rfl⟩⟩, fun k hk a _ pair z => ?_⟩
  have membership : z ∈ cumulativeLevel k ↔ ∃ l ∈ k, z ⊆ cumulativeLevel l :=
    mem_cumulativeLevel (IsOrdinal.of_mem hk).toOrdinal
  rw [((spec _ _).mp pair).2, membership]
  have below (l : V) (hl : l ∈ k) := γ.ordinal.toIsTransitive.transitive k hk l hl
  exact ⟨fun ⟨l, hl, bound⟩ => ⟨l, hl, _, level_in_level γ (below l hl), (spec _ _).mpr ⟨below l hl, rfl⟩, bound⟩,
    fun ⟨l, hl, b, _, hb, bound⟩ => ⟨l, hl, ((spec l b).mp hb).2 ▸ bound⟩⟩

/-- Internal transfinite induction identifies every entry, without assuming
external well-foundedness or a functional graph. -/
theorem StageTrace.correct (γ : Ordinal V) {g W : V} (trace : StageTrace g (γ : V) W) :
    ∀ i ∈ (γ : V), ∀ a ∈ W, (⟨i, a⟩ₖ : V) ∈ g → a = cumulativeLevel i := by
  let P (i : V) := i ∈ (γ : V) → ∀ a ∈ W, (⟨i, a⟩ₖ : V) ∈ g → a = cumulativeLevel i
  have defined : ℒₛₑₜ-predicate[V] P := by
    unfold P
    have h := cumulativeLevel_defined (V := V)
    definability
  have all : ∀ i : Ordinal V, P i := by
    apply transfinite_induction P defined
    intro i earlier hi a ha edge
    apply mem_ext_iff.mpr
    intro z
    rw [trace.2 i hi a ha edge z, mem_cumulativeLevel i]
    have below (k : V) (hk : k ∈ (i : V)) : k ∈ (γ : V) := γ.ordinal.toIsTransitive.transitive i.val hi k hk
    have correct (k : V) (hk : k ∈ (i : V)) (b : V) (hb : b ∈ W) (atB : (⟨k, b⟩ₖ : V) ∈ g) :
        b = cumulativeLevel k := earlier (IsOrdinal.of_mem hk).toOrdinal hk (below k hk) b hb atB
    constructor
    · rintro ⟨k, hk, b, hb, atB, bound⟩
      exact ⟨k, hk, correct k hk b hb atB ▸ bound⟩
    · rintro ⟨k, hk, bound⟩
      obtain ⟨b, hb, atB⟩ := trace.1 k (below k hk)
      exact ⟨k, hk, b, hb, atB, (correct k hk b hb atB).symm ▸ bound⟩
  intro i hi
  exact all (IsOrdinal.of_mem hi).toOrdinal hi

end OpenTuring.SetTheory.Rank
