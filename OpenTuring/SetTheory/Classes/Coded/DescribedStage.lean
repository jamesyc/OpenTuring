module
public import OpenTuring.SetTheory.Classes.Coded.StageEnumeration

/-! Successor-stage covers with a separately enumerated description set.
The covering carrier need not itself contain formula words. -/
@[expose] public section

namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Choice OpenTuring.SetTheory.Coding.FormulaWords

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Fixed data consist of a covering carrier, a word carrier, and four
actual cover graphs.  The state contains a stage and its cover code. -/
noncomputable def describedSuccessor (data state : V) : V :=
  let C := kpair.π₁ data
  let tail := kpair.π₂ data
  let words := kpair.π₁ tail
  let extras := kpair.π₂ tail
  let pairs := kpair.π₁ extras
  let fixed := kpair.π₂ extras
  let carrierTuples := kpair.π₁ fixed
  let wordCover := kpair.π₁ (kpair.π₂ fixed)
  let omega := kpair.π₂ (kpair.π₂ fixed)
  let S := kpair.π₁ state
  let previous := kpair.π₂ state
  let images := coverTupleCode C pairs carrierTuples previous
  let descriptions := coverProductCode C pairs wordCover
    (coverProductCode C pairs omega images)
  ⟨definableSubsets S, coverComposeCode descriptions (definableSubsetGraph words S)⟩ₖ

def describedSuccessorDef : SetTheorySemisentence 3 :=
  “out data state. ∃ C tail words extras pairs fixed ct rest wc omega S previous
      images byIndex descriptions next decode cover,
    !kpair.π₁.dfn C data ∧ !kpair.π₂.dfn tail data ∧
    !kpair.π₁.dfn words tail ∧ !kpair.π₂.dfn extras tail ∧
    !kpair.π₁.dfn pairs extras ∧ !kpair.π₂.dfn fixed extras ∧
    !kpair.π₁.dfn ct fixed ∧ !kpair.π₂.dfn rest fixed ∧
    !kpair.π₁.dfn wc rest ∧ !kpair.π₂.dfn omega rest ∧
    !kpair.π₁.dfn S state ∧ !kpair.π₂.dfn previous state ∧
    !coverTupleCodeDef images C pairs ct previous ∧
    !coverProductCodeDef byIndex C pairs omega images ∧
    !coverProductCodeDef descriptions C pairs wc byIndex ∧
    !definableSubsetsDef next S ∧ !definableSubsetGraphDef decode words S ∧
    !coverComposeCodeDef cover descriptions decode ∧ !kpair.dfn out next cover”

theorem describedSuccessor_defines :
    ℒₛₑₜ-function₂[V] (describedSuccessor : V → V → V) via describedSuccessorDef :=
  .mk fun v => by
    simp [describedSuccessorDef, describedSuccessor, kpair.π₁.defined.iff,
      kpair.π₂.defined.iff, coverTupleCode_defines.iff,
      coverProductCode_defines.iff, definableSubsets_defines.iff,
      definableSubsetGraph_defines.iff, coverComposeCode_defines.iff,
      kpair.defined.iff, Matrix.comp_vecCons', Function.comp_def,
      Matrix.vec_single_eq_const]

theorem describedSuccessor_stage (data state : V) :
    kpair.π₁ (describedSuccessor data state) = definableSubsets (kpair.π₁ state) := by
  simp only [describedSuccessor, kpair.π₁_kpair]

theorem describedSuccessor_spec {C words pairs ct wc cw S previous : V}
    (populated : IsNonempty C) (pairGraph : pairs ∈ (C ×ˢ C) ^ C)
    (pairOnto : range pairs = C ×ˢ C)
    (cTuples : CoverCode C (tupleUniverse C) ct)
    (cWords : CoverCode C words wc) (cOmega : CoverCode C (ω : V) cw)
    (pCover : CoverCode C S previous)
    (describes : ∀ y ∈ definableSubsets S, ∃ w ∈ words, IsFormulaWord w ∧
      ∃ i ∈ lh w, ∃ args ∈ tupleUniverse S,
        nodeArity w i = SetTheory.succ (lh args) ∧
        ∀ a ∈ S, a ∈ y ↔ Satisfies S w i (args ⁀' a)) :
    let next := describedSuccessor (⟨C, words, pairs, ct, wc, cw⟩ₖ : V)
      (⟨S, previous⟩ₖ : V)
    kpair.π₁ next = definableSubsets S ∧
      CoverCode C (definableSubsets S) (kpair.π₂ next) := by
  have tuples := coverTupleCode_spec populated pairGraph pairOnto cTuples pCover
  have descriptions := coverProductCode_spec pairGraph pairOnto cWords
    (coverProductCode_spec pairGraph pairOnto cOmega tuples)
  have graph := definableSubsetGraph_spec describes
  constructor
  · simp only [describedSuccessor, kpair.π₁_kpair]
  · simpa only [describedSuccessor, kpair.π₁_kpair, kpair.π₂_kpair] using
      coverComposeCode_spec descriptions graph.1 graph.2

end OpenTuring.SetTheory.RelativeHierarchy
