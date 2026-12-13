module
public import OpenTuring.SetTheory.Classes.TransitiveClassRanks
public import OpenTuring.SetTheory.Classes.Coded.TupleSemantics
public import OpenTuring.SetTheory.Classes.RelativeConstructibleModel
public import OpenTuring.SetTheory.Rank.CodedEmbedding
public import OpenTuring.SetTheory.Classes.Coded.SatisfactionAbsoluteness
public import OpenTuring.SetTheory.Classes.TransitiveClassStages
public import OpenTuring.SetTheory.Classes.FiniteConstructibleSubsets
public import OpenTuring.SetTheory.Coding.AssignmentCode
public import OpenTuring.SetTheory.Coding.CodedElementarity
public import OpenTuring.SetTheory.Classes.Coded.Sequences
public import OpenTuring.SetTheory.Rank.CodedLevels
public import OpenTuring.SetTheory.Classes.TransitiveClass
public import OpenTuring.SetTheory.Rank.FoundationSemantics
public import Mathlib.Order.Defs.PartialOrder

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible base_in_class class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Coding.AssignmentCode (At)
open OpenTuring.SetTheory.Coding.SetAssignments (CodedElementary)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A transitive set of parameters for adjoining one set to the relative
constructible class. Both named parameters belong to the initial stage. -/
@[expose] noncomputable def extensionBase (X parameter : V) : V :=
  TransitiveClosure.transClosure ({X, parameter} : V)

abbrev ExtendedPoint (X parameter : V) := ConstructiblePoint (extensionBase X parameter)

theorem class_extend_mem {X parameter a : V} (present : a ∈ ({X, parameter} : V)) :
    RelativeConstructible (extensionBase X parameter) a :=
  class_mem (base_in_class _) (TransitiveClosure.self_subset_transClosure a present)

theorem extension_has_base (X parameter : V) : RelativeConstructible (extensionBase X parameter) X :=
  class_extend_mem (by simp)

theorem extension_has_parameter (X parameter : V) : RelativeConstructible (extensionBase X parameter) parameter :=
  class_extend_mem (by simp)

/-- Adjoining a set to the constructible base preserves the original
relative constructible class when the base is transitive. -/
theorem extension_contains_class {X : V} (transitive : IsTransitive X) (parameter : V)
    {x : V} (constructed : RelativeConstructible X x) :
    RelativeConstructible (extensionBase X parameter) x := by
  let base := extensionBase X parameter
  letI := class_zf base
  let Xpoint : ExtendedPoint X parameter := ⟨X, extension_has_base X parameter⟩
  exact TransitiveClass.contains_constructible Xpoint transitive (OpenTuring.SetTheory.Classes.ordinal_in_class base) constructed

/-- The extension has the same cumulative ranks through its carrier. -/
theorem extension_rank_val {X : V} (γ : Ordinal V) (carrier : X = cumulativeLevel (γ : V))
    (parameter : V) (β : Ordinal V) (fits : β ≤ γ) :
    letI := class_zf (extensionBase X parameter)
    (cumulativeLevel (⟨β, OpenTuring.SetTheory.Classes.ordinal_in_class (extensionBase X parameter) β⟩ : ExtendedPoint X parameter)).val =
      cumulativeLevel (β : V) := by
  letI := class_zf (extensionBase X parameter)
  exact TransitiveClass.cumulativeLevel_val γ (carrier ▸ extension_has_base X parameter)
    (OpenTuring.SetTheory.Classes.ordinal_in_class (extensionBase X parameter)) β fits

/-- Agreement one rank above the carrier is equivalent to agreement on
the constructible subsets of the carrier. -/
theorem extension_power_agreement (X parameter : V) :
    letI := class_zf X
    letI := class_zf (extensionBase X parameter)
    (℘ (basePoint X)).val = (℘ (⟨X, extension_has_base X parameter⟩ : ExtendedPoint X parameter)).val ↔
      ∀ A ⊆ X, RelativeConstructible X A ↔ RelativeConstructible (extensionBase X parameter) A := by
  letI := class_zf X
  letI := class_zf (extensionBase X parameter)
  let old := basePoint X
  let new : ExtendedPoint X parameter := ⟨X, extension_has_base X parameter⟩
  constructor
  · intro same A included
    exact ((TransitiveClass.power_mem_iff old A).trans (and_iff_right included)).symm.trans
      ((Iff.of_eq (congrArg (fun S : V => A ∈ S) same)).trans
        ((TransitiveClass.power_mem_iff new A).trans (and_iff_right included)))
  · intro agree
    apply mem_ext_iff.mpr
    intro A
    rw [TransitiveClass.power_mem_iff, TransitiveClass.power_mem_iff]
    exact and_congr_right fun included => agree A included

/-- Agreement on subsets of the carrier and availability of the
restriction graph suffice to realize the rank axiom in the extension. -/
theorem extension_models_rank {X : V} (γ : Ordinal V) (carrier : X = cumulativeLevel (γ.succ : V))
    (parameter : V) (agreement : ∀ A ⊆ X,
      RelativeConstructible X A ↔ RelativeConstructible (extensionBase X parameter) A)
    {g : V} (present : RelativeConstructible (extensionBase X parameter) g)
    (coded : letI := class_zf X; CodedElementary (℘ (basePoint X)).val g)
    (moves : ∃ x ∈ X, ¬At (fun a b : V => a ∈ b) g x x) :
    letI := class_zf (extensionBase X parameter)
    (ExtendedPoint X parameter)↓[ℒₛₑₜ] ⊧ RankStatement.rankEmbeddingSentence := by
  letI := class_zf X
  let base := extensionBase X parameter
  letI := class_zf base
  let C : ExtendedPoint X parameter := ⟨X, extension_has_base X parameter⟩
  let index : ExtendedPoint X parameter := ⟨γ, OpenTuring.SetTheory.Classes.ordinal_in_class base γ⟩
  let δ := ((TransitiveClass.ordinal_iff index).mpr γ.ordinal).toOrdinal
  let graph : ExtendedPoint X parameter := ⟨g, present⟩
  have idx : (δ.succ.val).val = (γ.succ : V) := by
    simp only [Ordinal.succ_val, TransitiveClass.succ_val, δ, index]; rfl
  have rank : (cumulativeLevel δ.succ.val).val = X := by
    let top : ExtendedPoint X parameter := ⟨γ.succ, OpenTuring.SetTheory.Classes.ordinal_in_class base γ.succ⟩
    have equal : δ.succ.val = top := Subtype.ext idx
    rw [equal]
    exact (extension_rank_val γ.succ carrier parameter γ.succ le_rfl).trans carrier.symm
  have level : cumulativeLevel δ.succ.val = C := Subtype.ext rank
  have power : (℘ (basePoint X)).val = (℘ C).val :=
    (extension_power_agreement X parameter).mpr agreement
  have old : CodedElementary (℘ (basePoint X)).val g := coded
  have inner : CodedElementary (℘ C) graph := class_codedElementary_of_ambient (power ▸ old)
  obtain ⟨x, inside, moved⟩ := moves
  let critical : ExtendedPoint X parameter := ⟨x, class_mem C.property inside⟩
  have transitive : IsTransitive C := by
    apply (TransitiveClass.transitive_iff C).mpr
    change IsTransitive X
    rw [carrier]
    exact OpenTuring.SetTheory.Rank.level_transitive γ.succ
  have found : critical ∈ ℘ C := mem_power_iff.mpr (transitive.transitive critical inside)
  have changes : ¬At (fun a b : ExtendedPoint X parameter => a ∈ b) graph critical critical :=
    fun h => moved ((class_at_iff graph critical critical).mp h)
  refine RankStatement.models_iff_embedding.mpr ⟨δ, graph, ?_⟩
  rw [OpenTuring.SetTheory.Rank.level_succ δ.succ, level]
  exact ⟨inner, critical, found, changes⟩

end OpenTuring.SetTheory.RelativeHierarchy
