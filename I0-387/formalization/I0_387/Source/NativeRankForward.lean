module
public import OpenTuring.SetTheory.Rank.FoundationRankMap
public import I0_387.Source.RankLayerTruth
public import I0_387.Source.RankHighPoint
public import OpenTuring.SetTheory.Classes.ArityPromotion
public import OpenTuring.SetTheory.Rank.StageFinite
public import OpenTuring.SetTheory.Coding.FormulaArguments
public import OpenTuring.SetTheory.Coding.SetSatisfaction
public import OpenTuring.SetTheory.Omega.NaturalBounds

@[expose] public section

open OpenTuring.SetTheory.Rank (cumulativeLevel)

namespace I0_387.Source

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Rank OpenTuring.SetTheory.Choice
open OpenTuring.SetTheory.Classes.FiniteGame
open OpenTuring.SetTheory.Coding.FormulaWords (StagePoint IsFormulaWord matching_arguments_exist Satisfies)
open OpenTuring.OmegaInterpretation (mem_ofNat_iff ofNat_mem_of_lt)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun x y : V => x ∈ y)

theorem BinaryPreservation.binaryAgreement {d g : V} (binary : BinaryPreservation d g)
    (fn : g ∈ d ^ d) :
    BinaryAgreement (fun x y : StagePoint d => x.val ∈ y.val) (graphMap fn) := by
  intro φ a b
  let f := graphMap fn
  let input : Fin 2 → StagePoint d := two a b
  let output : Fin 2 → StagePoint d := two (f a) (f b)
  let slots (i : Fin 2) : V := (i.rev.val : V)
  have fits (i : Fin 2) : slots i ∈ (2 : V) := ofNat_mem_of_lt i.rev.isLt
  have empty : IsFormulaWord (∅ : V) := by simp [IsFormulaWord]
  obtain ⟨word, i, _, node, meaning⟩ := FiniteCompiler.compile φ ∅ (2 : V) slots
    empty (ofNat_mem_ω 2) fits
  obtain ⟨args, left⟩ := matching_arguments_exist input
  obtain ⟨images, right⟩ := matching_arguments_exist output
  have equal : f ∘ input = output := by
    funext i
    have small : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    rcases small i with rfl | rfl <;> rfl
  have reads : ReadsTuple g args images := by
    refine ⟨right.tuple.1, right.tuple.2.1.trans left.tuple.2.1.symm, ?_⟩
    intro j inside
    obtain ⟨slot, rfl⟩ := mem_ofNat_iff.mp (left.tuple.2.1 ▸ inside)
    have first : znth args (slot.val : V) = (input slot.rev).val := by
      simpa only [Fin.rev_rev] using left.reads slot.rev
    have last : znth images (slot.val : V) = (output slot.rev).val := by
      simpa only [Fin.rev_rev] using right.reads slot.rev
    rw [first, last, ← equal]
    exact (graphMap_entry_iff fn _ _).mpr rfl
  have before : Satisfies d word i args ↔ φ.eval (fun x y : StagePoint d => x.val ∈ y.val) input :=
    (meaning d args left.tuple).trans (by
      have same : (fun j => znth args (slots j)) = (fun j => (input j).val) := funext left.reads
      rw [same]
      exact FiniteCompiler.boundedEval_typed d φ input)
  have after : Satisfies d word i images ↔ φ.eval (fun x y : StagePoint d => x.val ∈ y.val) output :=
    (meaning d images right.tuple).trans (by
      have same : (fun j => znth images (slots j)) = (fun j => (output j).val) := funext right.reads
      rw [same]
      exact FiniteCompiler.boundedEval_typed d φ output)
  have law := binary word node.formed i node.indexMem (node.arityEq.symm ▸ subset_refl (2 : V))
    args images (node.arityEq.symm ▸ left.tuple) (node.arityEq.symm ▸ right.tuple) reads
  exact before.symm.trans (law.trans after)

theorem BinaryPreservation.unary {d g : V} (binary : BinaryPreservation d g)
    (fn : g ∈ d ^ d) : ArityPromotion.PreservesAt d g (succ (0 : V)) := by
  intro word well i inside arity args tuple images reads
  have bound : (succ (0 : V)) ⊆ (2 : V) := by
    have one : succ (0 : V) = ((1 : Nat) : V) := (num_succ_def (V := V) 0).symm
    rw [one]
    intro j hj
    obtain ⟨slot, rfl⟩ := mem_ofNat_iff.mp hj
    exact ofNat_mem_of_lt (slot.isLt.trans (by decide : 1 < 2))
  exact binary word well i inside (arity.symm ▸ bound) args images
    (arity.symm ▸ tuple) (arity.symm ▸ TypeBasis.ReadsTuple.imageTuple fn tuple reads) reads

/-- At a double-successor level, binary preservation suffices for the full
embedding sentence. Definable pair projections recover each higher arity. -/
theorem rank_embedding_of_binary (γ : Ordinal V) {g p : V}
    (fn : g ∈ cumulativeLevel (γ.succ.succ : V) ^ cumulativeLevel (γ.succ.succ : V))
    (binary : BinaryPreservation (cumulativeLevel (γ.succ.succ : V)) g)
    (pd : p ∈ cumulativeLevel (γ.succ.succ : V)) (moves : ⟨p,p⟩ₖ ∉ g) :
    V↓[ℒₛₑₜ] ⊧ rankEmbeddingSentence := by
  let α := γ.succ.succ
  let d := cumulativeLevel (α : V)
  let f := graphMap fn
  have graph (x y : StagePoint d) : ⟨x.val, y.val⟩ₖ ∈ g ↔ y = f x :=
    graphMap_entry_iff fn x y
  have agreement := binary.binaryAgreement fn
  have changed : ∃ x : StagePoint d, f x ≠ x := by
    let x : StagePoint d := ⟨p, pd⟩
    exact ⟨x, fun fixed => moves ((graph x x).mpr fixed.symm)⟩
  let pairing := Stage.pairing_of_binary α g f graph agreement changed
  have all := ArityPromotion.all_arities fn f graph agreement pairing (binary.unary fn)
  exact models_rank_embedding_of_function γ fn all ⟨p, pd, moves⟩

theorem models_rank_embedding_of_rankSpec (dc : PointedDC V) (h : rankSpec E true) :
    V↓[ℒₛₑₜ] ⊧ rankEmbeddingSentence := by
  obtain ⟨γ,g,fn,binary,p,pd,moves⟩ := rankSpec_doubleSuccessor dc h
  exact rank_embedding_of_binary γ fn binary pd moves

theorem source_rank_iff (dc : PointedDC V) (env : Nat → V) :
    revised.rank.eval E env ↔ V↓[ℒₛₑₜ] ⊧ rankEmbeddingSentence :=
  (rank387_iff E mem_irrefl env).trans
    ⟨models_rank_embedding_of_rankSpec dc, rankSpec_of_models_rank_embedding⟩

end I0_387.Source
