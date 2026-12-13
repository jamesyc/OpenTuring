module
public import I0_387.Source.RankLayers
public import I0_387.Source.RankHeight
public import OpenTuring.SetTheory.Classes.FoundationElementarity
public import OpenTuring.SetTheory.Coding.FoundationFormulaEncoding
public import OpenTuring.SetTheory.Omega.NaturalBounds

@[expose] public section

set_option maxHeartbeats 1200000

namespace I0_387.Source

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Classes.InternalGame
open OpenTuring.SetTheory.Coding.FormulaWords (IsFormulaWord nodeArity Tuple Satisfies
  encode_foundation_formula matching_arguments_exist StagePoint)
open OpenTuring.OmegaInterpretation (mem_ofNat_iff ofNat_mem_of_lt)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun x y : V => x ∈ y)

private theorem preserves_binary {d j g : V} (layers : GameLayers (positionReading d) d j)
    (trans : IsTransitive d) (point : ∃ x, x ∈ d)
    (totalG : total E d j) (dir : upper E j)
    (entries : ∀ x y, ⟨x, y⟩ₖ ∈ g ↔ x ∈ d ∧ y ∈ d ∧ graph E d j x y)
    {word i a b : V} (well : IsFormulaWord word) (inWord : i ∈ lh word)
    (arity : nodeArity word i ⊆ (2 : V))
    (as : Tuple d a (nodeArity word i)) (bs : Tuple d b (nodeArity word i))
    (reads : ReadsTuple g a b) : Satisfies d word i a ↔ Satisfies d word i b := by
  obtain ⟨x,xd⟩ := point
  obtain ⟨_,_,t,tj,_⟩ := totalG x xd
  let entry (t : {t : V // t ∈ j}) (x y : V) := x ∈ t.val ∧ ∃ u ∈ t.val, y ∈ u ∧ u ∉ d
  apply layers.preserves_binary_of_tokens trans ⟨x,xd⟩ (⟨t,tj⟩ : {t : V // t ∈ j}) entry
    _ _ well inWord arity as bs reads
  · intro x y xy
    obtain ⟨s,sj,data⟩ := ((entries x y).mp xy).2.2
    exact ⟨⟨s,sj⟩,data⟩
  · intro a b
    obtain ⟨p,pj,ap,bp⟩ := dir a.val a.property b.val b.property
    exact ⟨p,pj,fun _ _ h => ⟨a.val,ap,h⟩,fun _ _ h => ⟨b.val,bp,h⟩⟩

def BinaryPreservation (d g : V) : Prop :=
  ∀ word, IsFormulaWord word → ∀ i ∈ lh word, nodeArity word i ⊆ (2 : V) →
    ∀ a b, Tuple d a (nodeArity word i) → Tuple d b (nodeArity word i) →
      ReadsTuple g a b → (Satisfies d word i a ↔ Satisfies d word i b)

theorem preservesLargest_of_binary {d g : V} (preserves : BinaryPreservation d g) :
    PreservesLargest d g := by
  intro a b entry
  have empty : IsFormulaWord (∅ : V) := by simp [IsFormulaWord]
  obtain ⟨word, i, encoded⟩ := encode_foundation_formula largestFormula ∅ empty
  obtain ⟨args, input⟩ := matching_arguments_exist (![a] : Fin 1 → StagePoint d)
  obtain ⟨out, image⟩ := matching_arguments_exist (![b] : Fin 1 → StagePoint d)
  have reads : ReadsTuple g args out := by
    refine ⟨image.tuple.1, image.tuple.2.1.trans input.tuple.2.1.symm, ?_⟩
    intro j inside
    obtain ⟨slot, rfl⟩ := mem_ofNat_iff.mp (input.tuple.2.1 ▸ inside)
    have first : znth args (slot.val : V) = ((![a] : Fin 1 → StagePoint d) slot.rev).val := by
      simpa only [Fin.rev_rev] using input.reads slot.rev
    have last : znth out (slot.val : V) = ((![b] : Fin 1 → StagePoint d) slot.rev).val := by
      simpa only [Fin.rev_rev] using image.reads slot.rev
    rw [first, last]
    have idx : slot.rev = 0 := Subsingleton.elim _ _
    simpa only [idx, Matrix.cons_val_zero] using entry
  have bound : nodeArity word i ⊆ (2 : V) := by
    rw [encoded.arity]
    intro j inside
    obtain ⟨slot, rfl⟩ := mem_ofNat_iff.mp inside
    exact ofNat_mem_of_lt (slot.isLt.trans (by decide : 1 < 2))
  have law := preserves word encoded.formed i encoded.indexMem bound args out
    (encoded.arity.symm ▸ input.tuple) (encoded.arity.symm ▸ image.tuple) reads
  exact (encoded.evaluates input).symm.trans (law.trans (encoded.evaluates image))

/-- The native rank sentence produces a set-coded map preserving all
internally coded formulas with at most two free variables. -/
theorem rankSpec_binaryPreservation (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (h : rankSpec E true) :
    ∃ d g : V, OpenTuring.SetTheory.Rank.IsLevel d ∧ g ∈ d ^ d ∧
      BinaryPreservation d g ∧
      ∃ p ∈ d, ⟨p, p⟩ₖ ∉ g ∧ high E d p := by
  obtain ⟨d, j, k, t, st, atom, pred, initial, totalG, directed, movedG⟩ := h
  change t = j at initial
  subst t
  obtain ⟨g, fn, reads, _⟩ := directedGame_graph st atom pred totalG directed
  obtain ⟨layers⟩ := nativeGameLayers dc atom pred
  obtain ⟨p, pd, moves, highPoint⟩ := movedG
  refine ⟨d, g, (stage_iff_cumulativeLevel d).mp st, fn, ?_,
    p, pd, fun fixed => moves ((reads p p).mp fixed).2.2, highPoint⟩
  intro word well i inside arity a b as bs mapped
  exact preserves_binary layers (stage_transitive st) ⟨p, pd⟩ totalG directed reads
    well inside arity as bs mapped

/-- The emitted rank has a double-successor carrier even before the
remaining higher-arity preservation obligations are discharged. -/
theorem rankSpec_doubleSuccessor (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (h : rankSpec E true) :
    ∃ γ : Ordinal V, let d := OpenTuring.SetTheory.Rank.cumulativeLevel (γ.succ.succ : V)
      ∃ g ∈ d ^ d, BinaryPreservation d g ∧ ∃ p ∈ d, ⟨p, p⟩ₖ ∉ g := by
  obtain ⟨d, g, level, fn, binary, p, pd, moves, highPoint⟩ := rankSpec_binaryPreservation dc h
  obtain ⟨γ, rfl⟩ := rank_height_of_preservesLargest level fn
    (preservesLargest_of_binary binary) pd moves highPoint
  exact ⟨γ, g, fn, binary, p, pd, moves⟩

end I0_387.Source
