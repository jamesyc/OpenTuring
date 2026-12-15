module
public import OpenTuring.SetTheory.Order.FiniteSets

/-! An actual host union for an externally finite list of set parameters.
Each member may be internally nonstandard finite. This construction is for
the fixed finite parameter lists of ordinary formulas. -/
@[expose] public section
namespace OpenTuring.SetTheory.Order
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def finiteFamilyUnion : {n : Nat} → (Fin n → V) → V
  | 0, _ => ∅
  | _ + 1, family => family 0 ∪ finiteFamilyUnion (fun i => family i.succ)

theorem mem_finiteFamilyUnion {n : Nat} (family : Fin n → V) (x : V) :
    x ∈ finiteFamilyUnion family ↔ ∃ i, x ∈ family i := by
  induction n with
  | zero => simp [finiteFamilyUnion]
  | succ n ih =>
    rw [finiteFamilyUnion,mem_union_iff,ih]
    constructor
    · intro member
      rcases member with first | ⟨i, later⟩
      · exact ⟨0, first⟩
      · exact ⟨i.succ, later⟩
    · rintro ⟨i, member⟩
      cases i using Fin.cases with
      | zero => exact .inl member
      | succ i => exact .inr ⟨i, member⟩

theorem finiteFamilyUnion_finite {n : Nat} (family : Fin n → V)
    (finite : ∀ i, InternallyFinite (family i)) : InternallyFinite (finiteFamilyUnion family) := by
  induction n with
  | zero => exact InternallyFinite.empty
  | succ n ih => exact (finite 0).union (ih _ (fun i => finite i.succ))

theorem finiteFamilyUnion_subset {n : Nat} {family : Fin n → V} {carrier : V}
    (typed : ∀ i, family i ⊆ carrier) : finiteFamilyUnion family ⊆ carrier := by
  intro x member
  obtain ⟨i, inside⟩ := (mem_finiteFamilyUnion family x).mp member
  exact typed i x inside

theorem subset_finiteFamilyUnion {n : Nat} (family : Fin n → V) (i : Fin n) :
    family i ⊆ finiteFamilyUnion family :=
  fun x member => (mem_finiteFamilyUnion family x).mpr ⟨i,member⟩

end OpenTuring.SetTheory.Order
