module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalAtomTruthSets
public import OpenTuring.SetTheory.Supported.FourLevelFrameCoding

/-! The actual bad-support marker bits attached to evaluated sets. The
four levels and the selected object form one represented context, so
literal window agreement gives literal equality of the selected bad-path
set. No equivariance of a least-choice operation is used. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation (arithmeticTranslation projectOmega model_mem_omega)
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def frameContext (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (placement code position : V) : V :=
  Tower.FourLevelFrame.make
    (znth placement (NaturalOffsets.shift 2 position))
    (znth placement (NaturalOffsets.shift 1 position))
    (znth placement position)
    (znth placement (NaturalOffsets.shift (-1) position))
    (InternalEvaluation.eval localAlgebra placement code position)

theorem frameContext_defined (localAlgebra : LocalEvaluation.LocalAlgebra V) :
    ℒₛₑₜ-function₃[V] (frameContext localAlgebra) := by
  unfold frameContext
  apply Language.DefinableFunction₅.comp (hF := Tower.FourLevelFrame.make_defined)
  · let _ := NaturalOffsets.shift_defined (V := V) 2
    definability
  · let _ := NaturalOffsets.shift_defined (V := V) 1
    definability
  · definability
  · let _ := NaturalOffsets.shift_defined (V := V) (-1)
    definability
  · exact InternalEvaluation.eval_defined localAlgebra

noncomputable def badPaths (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (placement code position : V) : V :=
  Tower.FourLevelFrame.paths ladder top (frameContext localAlgebra placement code position)

theorem badPaths_defined (localAlgebra : LocalEvaluation.LocalAlgebra V) :
    ℒₛₑₜ-function₃[V] (badPaths ladder top localAlgebra) :=
  Language.DefinableFunction₁.comp (hF := Tower.FourLevelFrame.paths_defined ladder top)
    (frameContext_defined localAlgebra)

theorem frameContext_local (localAlgebra : LocalEvaluation.LocalAlgebra V)
    {left right : V} {code center other : N}
    (agreement : NaturalWindows.Agree left right (5*code+5) center other) :
    frameContext localAlgebra left code.val center.val =
      frameContext localAlgebra right code.val other.val := by
  have five : (5 : N) ≤ 5*code+5 := by simp
  have two : (2 : N) ≤ 5*code+5 :=
    (show (2 : N) ≤ 5 from Nat.cast_le.mpr (by decide : 2 ≤ 5)).trans five
  have one : (1 : N) ≤ 5*code+5 :=
    (show (1 : N) ≤ 5 from by simp).trans five
  have highest := agreement.shift_entries (offset := 2) (by simpa using two)
  have upper := agreement.shift_entries (offset := 1) (by simpa using one)
  have lowest := agreement.shift_entries (offset := -1) (by simpa using one)
  unfold frameContext
  rw [highest.2.2,upper.2.2,agreement.centers,lowest.2.2,
    InternalEvaluation.eval_local localAlgebra left right code center other agreement]

theorem badPaths_local (localAlgebra : LocalEvaluation.LocalAlgebra V)
    {left right : V} {code center other : N}
    (agreement : NaturalWindows.Agree left right (5*code+5) center other) :
    badPaths ladder top localAlgebra left code.val center.val =
      badPaths ladder top localAlgebra right code.val other.val :=
  congrArg (Tower.FourLevelFrame.paths ladder top) (frameContext_local localAlgebra agreement)

theorem badPaths_finite (localAlgebra : LocalEvaluation.LocalAlgebra V)
    {placement code position : V}
    (valid : Tower.FourLevelFrame.Valid ladder top (frameContext localAlgebra placement code position)) :
    InternallyFinite (badPaths ladder top localAlgebra placement code position) :=
  valid.paths_finite ladder top

noncomputable def markerSet (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (placement cutoff position marker : V) : V :=
  sep cutoff (fun code => marker ∈ badPaths ladder top localAlgebra placement code position)
    (Language.DefinableRel.comp
      (Language.DefinableFunction₃.comp (hF := badPaths_defined ladder top localAlgebra)
        (Language.DefinableFunction.const placement) (Language.DefinableFunction.projection 0)
        (Language.DefinableFunction.const position)) (Language.DefinableFunction.const marker))

theorem mem_markerSet (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (placement cutoff position marker code : V) :
    code ∈ markerSet ladder top localAlgebra placement cutoff position marker ↔
      code ∈ cutoff ∧ marker ∈ badPaths ladder top localAlgebra placement code position := mem_sep_iff

theorem markerSet_defined (localAlgebra : LocalEvaluation.LocalAlgebra V) :
    ℒₛₑₜ-function₄[V] (markerSet ladder top localAlgebra) := by
  let _ := badPaths_defined ladder top localAlgebra
  have encoded : Language.DefinableRel₅ ℒₛₑₜ (fun output placement cutoff position marker : V =>
      ∀ code, code ∈ output ↔ code ∈ cutoff ∧ marker ∈ badPaths ladder top localAlgebra placement code position) := by
    definability
  apply encoded.of_iff
  intro inputs
  change inputs 0 = markerSet ladder top localAlgebra (inputs 1) (inputs 2) (inputs 3) (inputs 4) ↔ _
  exact mem_ext_iff.trans (by simp only [mem_markerSet])

theorem markerSet_mem_powerset (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (placement cutoff position marker : V) :
    markerSet ladder top localAlgebra placement cutoff position marker ∈ ℘ cutoff :=
  mem_power_iff.mpr fun _ member => (mem_markerSet ladder top localAlgebra _ _ _ _ _ |>.mp member).1

theorem markerSet_bit_iff (localAlgebra : LocalEvaluation.LocalAlgebra V)
    {left right cutoff center other first second code : V}
    (same : markerSet ladder top localAlgebra left cutoff center first =
      markerSet ladder top localAlgebra right cutoff other second)
    (below : code ∈ cutoff) :
    first ∈ badPaths ladder top localAlgebra left code center ↔
      second ∈ badPaths ladder top localAlgebra right code other := by
  have equalMembership := congrArg (fun set : V => code ∈ set) same
  simpa only [mem_markerSet,below,true_and] using equalMembership.to_iff

theorem markerSet_bit_fixed (localAlgebra : LocalEvaluation.LocalAlgebra V)
    {left right cutoff first second : V} {code center other : N}
    (same : markerSet ladder top localAlgebra left cutoff center.val first =
      markerSet ladder top localAlgebra right cutoff other.val second)
    (below : code.val ∈ cutoff)
    (agreement : NaturalWindows.Agree left right (5*code+5) center other) :
    first ∈ badPaths ladder top localAlgebra left code.val center.val ↔
      second ∈ badPaths ladder top localAlgebra left code.val center.val := by
  have bits := markerSet_bit_iff ladder top localAlgebra same below
  rw [← badPaths_local ladder top localAlgebra agreement] at bits
  exact bits

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
