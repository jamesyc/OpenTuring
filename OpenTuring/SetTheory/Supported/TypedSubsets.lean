module
public import OpenTuring.SetTheory.Supported.TypedSyntax

/-! Host Separation and setwise stability of the subset defined by a fixed
typed formula. Its invariance follows from the represented maps and fixed
parameters, rather than from a stability premise for the resulting subset. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def TypedFormula.definedSubset {height n : Nat} {sorts : Fin n → Fin height}
    {candidate : Fin height} (formula : TypedFormula (Fin.cases candidate sorts))
    (pool types books decoders : V) (levels : Fin height → V) (parameters : Fin n → V) : V :=
  sep (typeAt pool types (levels candidate))
    (fun x => formula.Holds pool types books decoders levels (x :> parameters))
    (formula.predicate_defined pool types books decoders levels parameters)

theorem TypedFormula.mem_definedSubset {height n : Nat} {sorts : Fin n → Fin height}
    {candidate : Fin height} (formula : TypedFormula (Fin.cases candidate sorts))
    (pool types books decoders : V) (levels : Fin height → V) (parameters : Fin n → V) (x : V) :
    x ∈ formula.definedSubset pool types books decoders levels parameters ↔
      x ∈ typeAt pool types (levels candidate) ∧
        formula.Holds pool types books decoders levels (x :> parameters) := mem_sep_iff

theorem TypedFormula.definedSubset_typed {height n : Nat} {sorts : Fin n → Fin height}
    {candidate : Fin height} (formula : TypedFormula (Fin.cases candidate sorts))
    (pool types books decoders : V) (levels : Fin height → V) (parameters : Fin n → V) :
    formula.definedSubset pool types books decoders levels parameters ⊆ typeAt pool types (levels candidate) :=
  fun x member => (formula.mem_definedSubset pool types books decoders levels parameters x).mp member |>.1

theorem TypedFormula.definedSubset_image {height n : Nat} {sorts : Fin n → Fin height}
    {candidate : Fin height} (formula : TypedFormula (Fin.cases candidate sorts))
    {pool types books decoders : V} {levels maps : Fin height → V}
    (permutations : ∀ sort, Permutation (typeAt pool types (levels sort)) (maps sort))
    (membership : PreservesTypedMembership pool books decoders levels maps)
    (parameters : Fin n → V) (fixed : ∀ i, (⟨parameters i, parameters i⟩ₖ : V) ∈ maps (sorts i)) :
    image (maps candidate) (formula.definedSubset pool types books decoders levels parameters) =
      formula.definedSubset pool types books decoders levels parameters := by
  apply mem_ext_iff.mpr
  intro target
  rw [mem_relationImage, formula.mem_definedSubset]
  constructor
  · rintro ⟨source, member, edge⟩
    have sourceIn := (formula.mem_definedSubset pool types books decoders levels parameters source).mp member
    exact ⟨(mem_of_mem_functions (permutations candidate).function edge).2,
      (formula.holds_fixed_parameters permutations membership parameters fixed edge).mp sourceIn.2⟩
  · rintro ⟨typed, holds⟩
    obtain ⟨source, edge⟩ := mem_range_iff.mp ((permutations candidate).onto.symm ▸ typed)
    refine ⟨source, (formula.mem_definedSubset pool types books decoders levels parameters source).mpr ⟨?_, ?_⟩, edge⟩
    · exact (mem_of_mem_functions (permutations candidate).function edge).1
    · exact (formula.holds_fixed_parameters permutations membership parameters fixed edge).mpr holds

end OpenTuring.SetTheory.Supported
