module
public import OpenTuring.SetTheory.Rank.FoundationRankMap
public import I0_387.Source.NativeGameLayers
public import I0_387.Source.RankHeight
public import OpenTuring.SetTheory.Coding.FormulaArguments

@[expose] public section

namespace I0_387.Source

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank OpenTuring.SetTheory.Classes
open OpenTuring.SetTheory.Coding.FormulaWords (StagePoint)
open I0_387Native

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun x y : V => x ∈ y)

/-- A coded elementary map and a high moved point realize all of the
emitted finite-type game clauses in the model itself. -/
theorem rankSpec_of_high_embedding {d g : V} (level : IsLevel d) (fn : g ∈ d ^ d)
    (preserves : PreservesSatisfaction d d g)
    (moves : ∃ p ∈ d, ⟨p, p⟩ₖ ∉ g ∧ high E d p) : rankSpec E true := by
  have st := (stage_iff_cumulativeLevel d).mpr level
  have trans := stage_transitive st
  let f := graphMap fn
  have reads (x y : StagePoint d) : ⟨x.val, y.val⟩ₖ ∈ g ↔ y = f x := graphMap_entry_iff fn x y
  let tokens := NativeTokens.hull d g
  refine ⟨d, tokens, NativeGameLayers.family d g, tokens, st, NativeGameLayers.first d g,
    NativeGameLayers.previous trans f reads fn preserves, rfl, ?_, NativeTokens.directed d g, ?_⟩
  · intro x hx
    let X : StagePoint d := ⟨x, hx⟩
    exact ⟨(f X).val, (f X).property, (NativeTokens.hull_graph d g trans f reads X (f X)).mpr rfl⟩
  · obtain ⟨x, xd, missing, upper⟩ := moves
    let X : StagePoint d := ⟨x, xd⟩
    exact ⟨x, xd, fun edge => missing ((reads X X).mpr
      ((NativeTokens.hull_graph d g trans f reads X X).mp edge)), upper⟩

end I0_387.Source
