module
public import OpenTuring.Logic.Membership.SortedFormula
public import OpenTuring.SetTheory.Supported.ObjectExtensionImages
public import OpenTuring.SetTheory.Actions.Permutations

/-! Fixed typed formulas on an external finite chain of represented stages.
The domains and graph permutations are actual sets of the host model. The
only action input is adjacent membership preservation, which can be supplied
by the already constructed extension-image theorem. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions
open OpenTuring.Logic.Membership

def NextSort {height : Nat} (lower upper : Fin height) : Prop := lower.val + 1 = upper.val

abbrev TypedFormula {height n : Nat} (types : Fin n → Fin height) := SortedFormula NextSort types

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def TypedFormula.Holds {height n : Nat} {sorts : Fin n → Fin height}
    (formula : TypedFormula sorts) (pool types books decoders : V) (levels : Fin height → V)
    (env : Fin n → V) : Prop :=
  SortedFormula.Holds (fun sort x => x ∈ typeAt pool types (levels sort))
    (fun sort x y => x ∈ objectExtension pool books decoders y (levels sort)) formula env

def PreservesTypedMembership {height : Nat} (pool books decoders : V)
    (levels maps : Fin height → V) : Prop :=
  ∀ lower upper, NextSort lower upper → ∀ x y x' y',
    (⟨x, x'⟩ₖ : V) ∈ maps lower → (⟨y, y'⟩ₖ : V) ∈ maps upper →
      (x ∈ objectExtension pool books decoders y (levels lower) ↔
        x' ∈ objectExtension pool books decoders y' (levels lower))

theorem typed_isomorphism {height : Nat} {pool types books decoders : V}
    {levels maps : Fin height → V}
    (permutations : ∀ sort, Permutation (typeAt pool types (levels sort)) (maps sort))
    (membership : PreservesTypedMembership pool books decoders levels maps) :
    SortedFormula.Isomorphism (Adjacent := NextSort)
      (fun sort x => x ∈ typeAt pool types (levels sort))
      (fun sort x y => x ∈ objectExtension pool books decoders y (levels sort))
      (fun sort x => x ∈ typeAt pool types (levels sort))
      (fun sort x y => x ∈ objectExtension pool books decoders y (levels sort))
      (fun sort x y => (⟨x, y⟩ₖ : V) ∈ maps sort) where
  total sort x inside := exists_of_mem_function (permutations sort).function x inside
  onto sort y inside := by
    obtain ⟨x, edge⟩ := mem_range_iff.mp ((permutations sort).onto.symm ▸ inside)
    exact ⟨x, (mem_of_mem_functions (permutations sort).function edge).1, edge⟩
  equal sort x y x' y' first second := by
    constructor
    · rintro rfl
      let _ := IsFunction.of_mem (permutations sort).function
      exact IsFunction.unique first second
    · rintro rfl
      exact (permutations sort).injective x y x' first second
  member := membership

theorem TypedFormula.holds_image {height n : Nat} {sorts : Fin n → Fin height}
    (formula : TypedFormula sorts) {pool types books decoders : V} {levels maps : Fin height → V}
    (permutations : ∀ sort, Permutation (typeAt pool types (levels sort)) (maps sort))
    (membership : PreservesTypedMembership pool books decoders levels maps)
    {env target : Fin n → V} (related : ∀ i, (⟨env i, target i⟩ₖ : V) ∈ maps (sorts i)) :
    formula.Holds pool types books decoders levels env ↔ formula.Holds pool types books decoders levels target :=
  formula.holds_isomorphism (typed_isomorphism permutations membership) related

/-- Fixing each parameter makes the formula's unary predicate invariant.
The free candidate is moved by its represented stage permutation. -/
theorem TypedFormula.holds_fixed_parameters {height n : Nat} {sorts : Fin n → Fin height}
    {candidate : Fin height} (formula : TypedFormula (Fin.cases candidate sorts))
    {pool types books decoders : V} {levels maps : Fin height → V}
    (permutations : ∀ sort, Permutation (typeAt pool types (levels sort)) (maps sort))
    (membership : PreservesTypedMembership pool books decoders levels maps)
    (parameters : Fin n → V) (fixed : ∀ i, (⟨parameters i, parameters i⟩ₖ : V) ∈ maps (sorts i))
    {source target : V} (edge : (⟨source, target⟩ₖ : V) ∈ maps candidate) :
    formula.Holds pool types books decoders levels (source :> parameters) ↔
      formula.Holds pool types books decoders levels (target :> parameters) := by
  apply formula.holds_image permutations membership
  intro i
  cases i using Fin.cases with
  | zero => exact edge
  | succ i => exact fixed i

end OpenTuring.SetTheory.Supported
