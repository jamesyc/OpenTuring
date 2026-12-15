module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalAtomLocality

/-! Represented cutoff truth colours. Separation produces an actual subset
of the internal cutoff; Replacement produces an actual colouring graph on
any represented set of placements. Translation locality identifies these
truth subsets directly, without enumerating the cutoff externally. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalAtoms
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation (arithmeticTranslation projectOmega model_mem_omega lt_iff_mem)
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Graphs
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V

noncomputable def truthSet (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    (placement cutoff position : V) : V :=
  sep cutoff (fun code => truth localAlgebra membership placement code position)
    (Language.DefinableRel₃.comp (hP := truth_defined localAlgebra membership membershipDefined)
      (Language.DefinableFunction.const placement) (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction.const position))

theorem mem_truthSet (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    (placement cutoff position code : V) :
    code ∈ truthSet localAlgebra membership membershipDefined placement cutoff position ↔
      code ∈ cutoff ∧ truth localAlgebra membership placement code position := mem_sep_iff

theorem truthSet_defined (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership) :
    ℒₛₑₜ-function₃[V] (truthSet localAlgebra membership membershipDefined) := by
  let _ := truth_defined localAlgebra membership membershipDefined
  have encoded : ℒₛₑₜ-relation₄[V] (fun output placement cutoff position =>
      ∀ code, code ∈ output ↔ code ∈ cutoff ∧ truth localAlgebra membership placement code position) := by
    definability
  apply encoded.of_iff
  intro inputs
  change inputs 0 = truthSet localAlgebra membership membershipDefined (inputs 1) (inputs 2) (inputs 3) ↔ _
  exact mem_ext_iff.trans (by simp only [mem_truthSet])

theorem truthSet_subset (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    (placement cutoff position : V) :
    truthSet localAlgebra membership membershipDefined placement cutoff position ⊆ cutoff :=
  fun _ member => ((mem_truthSet localAlgebra membership membershipDefined placement cutoff position _).mp member).1

theorem truthSet_mem_powerset (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    (placement cutoff position : V) :
    truthSet localAlgebra membership membershipDefined placement cutoff position ∈ ℘ cutoff :=
  mem_power_iff.mpr (truthSet_subset localAlgebra membership membershipDefined placement cutoff position)

theorem truthSet_eq_of (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    (left right cutoff center other : V)
    (same : ∀ code ∈ cutoff, truth localAlgebra membership left code center ↔ truth localAlgebra membership right code other) :
    truthSet localAlgebra membership membershipDefined left cutoff center =
      truthSet localAlgebra membership membershipDefined right cutoff other := by
  apply mem_ext_iff.mpr
  intro code
  rw [mem_truthSet,mem_truthSet]
  exact and_congr_right (same code)

theorem truthSet_local (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    {left right : V} {cutoff center other : N}
    (agreement : NaturalWindows.Agree left right (5*cutoff+6) center other) :
    truthSet localAlgebra membership membershipDefined left cutoff.val center.val =
      truthSet localAlgebra membership membershipDefined right cutoff.val other.val := by
  apply truthSet_eq_of
  intro code below
  have natural : code ∈ (ω : V) :=
    (show IsTransitive (ω : V) from inferInstance).mem_trans below (model_mem_omega cutoff)
  have before : projectOmega code < cutoff := by
    apply (lt_iff_mem _ _).mpr
    simpa only [Omega.project_value_of_mem natural] using below
  have window := agreement.mono (radius_mono (le_of_lt before))
  simpa only [Omega.project_value_of_mem natural] using truth_local localAlgebra membership window

theorem placementTruth_defined (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    (cutoff position : V) : ℒₛₑₜ-function₁[V]
      (fun placement => truthSet localAlgebra membership membershipDefined placement cutoff position) :=
  Language.DefinableFunction₃.comp (hF := truthSet_defined localAlgebra membership membershipDefined)
    (Language.DefinableFunction.projection 0) (Language.DefinableFunction.const cutoff)
    (Language.DefinableFunction.const position)

noncomputable def truthColorGraph (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    (placements cutoff position : V) : V :=
  functionGraphOver placements
    (fun placement => truthSet localAlgebra membership membershipDefined placement cutoff position)
    (placementTruth_defined localAlgebra membership membershipDefined cutoff position)

theorem truthColorGraph_function (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    (placements cutoff position : V) :
    truthColorGraph localAlgebra membership membershipDefined placements cutoff position ∈ (℘ cutoff) ^ placements :=
  functionGraphOver_function placements (℘ cutoff) _ _
    (fun placement _ => truthSet_mem_powerset localAlgebra membership membershipDefined placement cutoff position)

theorem truthColorGraph_value (localAlgebra : LocalEvaluation.LocalAlgebra V)
    (membership : V → V → V → V → Prop) (membershipDefined : ℒₛₑₜ-relation₄[V] membership)
    {placements cutoff position placement : V} (inside : placement ∈ placements) :
    value (truthColorGraph localAlgebra membership membershipDefined placements cutoff position) placement =
      truthSet localAlgebra membership membershipDefined placement cutoff position :=
  functionGraphOver_value placements _ _ inside

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.InternalAtoms
