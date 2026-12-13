module
public import OpenTuring.SetTheory.SetModel
public import OpenTuring.SetTheory.Membership.GraphRestriction

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.SquareRepresentation

open OpenTuring.Calculus.RelationEquations

open OpenTuring.Logic.FirstOrder

variable {A : Type u} {V : Type v} {M : Algebra A}

namespace SquareContext

variable (N : SquareContext M V)

theorem restriction_exists (original domain : V) :
    ∃ result, OpenTuring.SetTheory.Membership.Restricts N.mem original domain result :=
  N.separate [] (Definable.boundedEx (S := N.square) (n := 2) (i := 1) (by decide) _
    (Definable.ex (Definable.orderedPair (N := N) (n := 4) (i := 1) (j := 0) (k := 2)
      (by decide) (by decide) (by decide)))) original domain

noncomputable def restrictGraph (original domain : V) : V :=
  Classical.choose (N.restriction_exists original domain)

theorem restricts_canonical (original domain : V) : OpenTuring.SetTheory.Membership.Restricts N.mem original domain (N.restrictGraph original domain) :=
  Classical.choose_spec (N.restriction_exists original domain)

end SquareContext

namespace Definable

variable {N : SquareContext M V} {n i j k : Nat}

theorem restricts (hi : i < n) (hj : j < n) (hk : k < n) :
    N.square.Definable n (fun s => OpenTuring.SetTheory.Membership.Restricts N.mem (s i) (s j) (s k)) :=
  all (iff (mem (i := 0) (j := k + 1) (by omega) (by omega))
    ((mem (i := 0) (j := i + 1) (by omega) (by omega)).and
      (boundedEx (i := j + 1) (by omega) _
        (ex (orderedPair (i := 1) (j := 0) (k := 2) (by omega) (by omega) (by omega))))))

end Definable
end OpenTuring.SquareRepresentation
