module
public import I0_387.Source.NativeRankReverse
public import OpenTuring.SetTheory.Rank.MovedSuperset

@[expose] public section

namespace I0_387.Source

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Rank

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun x y : V => x ∈ y)

theorem rankSpec_of_models_rank_embedding
    (h : V↓[ℒₛₑₜ] ⊧ rankEmbeddingSentence) : rankSpec E true := by
  obtain ⟨γ, g, fn, preserves, moves⟩ := models_rank_embedding_iff.mp h
  apply rankSpec_of_high_embedding ⟨(γ.succ.succ : V), γ.succ.succ.ordinal, rfl⟩ fn preserves
  obtain ⟨p, hp, moved, covers⟩ := exists_moved_superset_of_rank_embedding γ fn preserves moves
  refine ⟨p, hp, moved, fun a ha b hb z hz => covers z ?_⟩
  have ar := mem_power_iff.mp (level_succ γ.succ ▸ ha) b hb
  exact mem_power_iff.mp (level_succ γ ▸ ar) z hz

end I0_387.Source
