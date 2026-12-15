module
public import OpenTuring.SetTheory.Classes.HostedSampleBounds
public import OpenTuring.SetTheory.Classes.RelativeConstructibleClosure
public import OpenTuring.SetTheory.Square.FoundationOperations

/-! The actual relative constructible class realizes the elementary closure
used in the common sample-bound theorem. Its defining formula is translated
through the existing scoped syntax adapters; no host-membership predicate is
postulated. The underlying square context retains its full class parameters. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Classes
variable {A : Type u} {V : Type} {M : Algebra A} (N : SquareContext M V)
variable [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (membership : ∀x y : V, N.mem x y ↔ x ∈ y)
include membership

theorem constructible_class (closed : N.ClassComprehension) (base : V) :
    ∃host, (∀x, N.square.rel host x x ↔ RelativeConstructible base x) ∧
      N.OrdinalClosedClass host := by
  have raw : N.square.Definable 2 (fun env => RelativeConstructible (env 0) (env 1)) := by
    apply (N.foundation_formula_of_membership membership relativeConstructibleDef).congr
    intro env
    exact relativeConstructible_defines.iff (fun i => env i.val)
  let slots : Nat → Nat := fun i => if i = 0 then 2 else 0
  have selected := raw.reindex (m := 3) slots (by intro i _; simp only [slots]; split <;> decide)
  obtain ⟨host,reading⟩ := closed.withParameters [base] selected
  have hostReading (x : V) : N.square.rel host x x ↔ RelativeConstructible base x := by
    exact reading x x
  refine ⟨host,hostReading,?_⟩
  constructor
  · intro x ordinal
    apply (hostReading x).mpr
    exact ordinal_in_class base ⟨x,N.foundation_ordinal_of_internal membership ordinal⟩
  · intro x y left right
    apply (hostReading _).mpr
    rw [N.foundation_pair_eq membership x y]
    exact class_pair ((hostReading x).mp left) ((hostReading y).mp right)
  · intro x member
    apply (hostReading _).mpr
    rw [N.foundation_union_eq membership x]
    exact class_union ((hostReading x).mp member)

/-- A single bound works for every internal finite length, with both the
chosen ordinal set and its order-isomorphism graph in the actual constructible
class. The unbounded ordinal class may use arbitrary represented parameters. -/
theorem constructible_samples_common_bound (closed : N.ClassComprehension)
    (base : V) {e : A} (unbounded : N.UnboundedOrdinalClass e) {w : V}
    (omega : OpenTuring.SetTheory.Arithmetic.Omega N.mem w) :
    ∃host bound, (∀x, N.square.rel host x x ↔ RelativeConstructible base x) ∧
      OpenTuring.SetTheory.Membership.Ordinal N.mem bound ∧
        ∀n, N.mem n w → N.HostedSamplesBelow host e n bound := by
  obtain ⟨host,reading,hostClosed⟩ := N.constructible_class membership closed base
  obtain ⟨bound,ordinal,samples⟩ := N.hostedSamples_common_bound hostClosed unbounded omega
  exact ⟨host,bound,reading,ordinal,samples⟩

end OpenTuring.SquareRepresentation.SquareContext
