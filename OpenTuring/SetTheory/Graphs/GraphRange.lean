module
public import OpenTuring.SetTheory.Graphs.GraphRestriction
public import OpenTuring.SetTheory.Square.MembershipSchemas
public import OpenTuring.SetTheory.Membership.RankStep

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.SquareRepresentation

open OpenTuring.Calculus.RelationEquations

open OpenTuring.Logic.FirstOrder

variable {A : Type u} {V : Type v} {M : Algebra A}

namespace SquareContext

variable (N : SquareContext M V)

/-- Two powersets of a common cover bound all pair codes with both
coordinates in the cover. -/
theorem orderedPair_bound {a b cover : V} (ha : N.mem a cover) (hb : N.mem b cover) :
    N.mem (N.orderedPair a b) (N.power (N.power cover)) := by
  apply (N.mem_power _ _).mpr
  intro u hu
  rcases (N.operations.pairs.mem_pair _ _ _).mp hu with rfl | rfl <;>
    apply (N.mem_power _ _).mpr
  · intro x hx
    exact ((N.mem_singleton _ _).mp hx).symm ▸ ha
  · intro x hx
    rcases (N.operations.pairs.mem_pair _ _ _).mp hx with rfl | rfl
    · exact ha
    · exact hb

def IsRange (graph set : V) : Prop :=
  ∀ y, N.mem y set ↔ ∃ x, OpenTuring.SetTheory.Arithmetic.At N.mem graph x y

theorem range_exists (graph : V) : ∃ set, N.IsRange graph set :=
  OpenTuring.SetTheory.Membership.range_exists N.pureSchemas.replacement graph

noncomputable def range (graph : V) : V := Classical.choose (N.range_exists graph)

theorem mem_range (graph y : V) : N.mem y (N.range graph) ↔ ∃ x, OpenTuring.SetTheory.Arithmetic.At N.mem graph x y :=
  Classical.choose_spec (N.range_exists graph) y

theorem range_unique {graph a b : V} (ha : N.IsRange graph a) (hb : N.IsRange graph b) : a = b :=
  N.operations.extensional a b fun y => (ha y).trans (hb y).symm

end SquareContext

namespace Definable

variable {N : SquareContext M V} {n i j : Nat}

theorem range (hi : i < n) (hj : j < n) :
    N.square.Definable n (fun env => N.IsRange (env i) (env j)) :=
  all (iff (mem (i := 0) (j := j + 1) (by omega) (by omega))
    (ex (graphValue (i := i + 2) (j := 0) (k := 1) (by omega) (by omega) (by omega))))

theorem powerset (hi : i < n) (hj : j < n) :
    N.square.Definable n (fun env => ∀ x, N.mem x (env j) ↔ OpenTuring.SetTheory.Membership.Subset N.mem x (env i)) :=
  all (iff (mem (i := 0) (j := j + 1) (by omega) (by omega))
    (subset (i := 0) (j := i + 1) (by omega) (by omega)))

end Definable
end OpenTuring.SquareRepresentation
