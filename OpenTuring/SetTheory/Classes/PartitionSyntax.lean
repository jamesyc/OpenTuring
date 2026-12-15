module
public import OpenTuring.SetTheory.Classes.OrdinalSamples
public import OpenTuring.SetTheory.Classes.RecurrenceCapabilities
public import OpenTuring.SetTheory.Classes.ModelSyntax

/-! Class partition predicates and their first-order ingredients. The
partition property itself quantifies over represented classes; it is not
asserted to be a set-language induction predicate. Its sample parameter is
an object of the given model, rather than an external natural number. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Arithmetic
variable {A : Type u} {V : Type v} {M : Algebra A}

namespace Definable
variable {N : SquareContext M V}

theorem adjoin {d i j k : Nat} (hi : i < d) (hj : j < d) (hk : k < d) :
    N.square.Definable d (fun env => env k = N.succDomain (env i) (env j)) := by
  have meaning := Definable.all ((mem (N := N) (n := d+1) (i := 0) (j := k+1)
    (by omega) (by omega)).iff
    ((mem (N := N) (n := d+1) (i := 0) (j := i+1) (by omega) (by omega)).or
      (eq (n := d+1) (i := 0) (j := j+1) (by omega) (by omega))))
  apply meaning.congr
  intro env
  constructor
  · intro spec
    exact N.operations.extensional _ _ fun x => (spec x).trans (N.mem_succDomain _ _ x).symm
  · intro same
    change ∀x, N.mem x (env k) ↔ N.mem x (env i) ∨ x = env j
    rw [same]
    exact N.mem_succDomain _ _

end Definable

namespace SquareContext
variable (N : SquareContext M V)

def UnboundedOrdinalClass (e : A) : Prop :=
  ∀beta, Ordinal N.mem beta → ∃gamma,
    Ordinal N.mem gamma ∧ N.mem beta gamma ∧ N.square.rel e gamma gamma

def ClassColouring (e f : A) (n palette : V) : Prop :=
  ∀sample, N.OrdinalSample e n sample → ∃colour,
    N.mem colour palette ∧ N.square.rel f sample colour ∧
      ∀other, N.mem other palette → N.square.rel f sample other → other = colour

def Homogeneous (h f : A) (n colour : V) : Prop :=
  ∀sample, N.OrdinalSample h n sample → N.square.rel f sample colour

def PartitionProperty (n : V) : Prop :=
  ∀e f palette, N.UnboundedOrdinalClass e → N.ClassColouring e f n palette →
    ∃h colour, N.UnboundedOrdinalClass h ∧
      (∀x, N.square.rel h x x → N.square.rel e x x) ∧
        N.mem colour palette ∧ N.Homogeneous h f n colour

def NextOrdinal (e : A) (beta gamma : V) : Prop :=
  Ordinal N.mem gamma ∧ N.mem beta gamma ∧ N.square.rel e gamma gamma ∧
    ∀earlier, N.mem earlier gamma → ¬(N.mem beta earlier ∧ N.square.rel e earlier earlier)

def ColourExtension (f : A) (sample gamma colour : V) : Prop :=
  N.square.rel f (N.succDomain sample gamma) colour

def RecurrentColour (e f : A) (code index : V) : Prop :=
  ∃sample colour gamma, OrderedPair N.mem sample colour code ∧
    N.NextOrdinal e index gamma ∧ N.ColourExtension f sample gamma colour

def LimitColour (trace : A) (palette sample colour : V) : Prop :=
  N.mem colour palette ∧
    N.square.rel trace (N.orderedPair sample colour) (N.orderedPair sample colour)

def GoodColourExtension (e f limit : A) (n a gamma : V) : Prop :=
  ∀sample, Subset N.mem sample a → N.OrdinalSample e n sample →
    ∀colour, N.square.rel limit sample colour → N.ColourExtension f sample gamma colour

theorem nextOrdinal_def (e : A) {d i j : Nat} (hi : i < d) (hj : j < d) :
    N.square.Definable d (fun env => N.NextOrdinal e (env i) (env j)) := by
  have noEarlier := Definable.boundedAll hj _
    ((Definable.mem (N := N) (n := d+1) (i := i+1) (j := 0) (by omega) (by omega)).and
      (Definable.atom (S := N.square) e (n := d+1) (i := 0) (j := 0)
        (by omega) (by omega))).not
  exact (Definable.ordinal (N := N) hj).and ((Definable.mem (N := N) hi hj).and
    ((Definable.atom (S := N.square) e hj hj).and noEarlier))

theorem colourExtension_def (f : A) {d i j k : Nat} (hi : i < d) (hj : j < d) (hk : k < d) :
    N.square.Definable d (fun env => N.ColourExtension f (env i) (env j) (env k)) := by
  have meaning := Definable.ex ((Definable.adjoin (N := N) (d := d+1)
    (i := i+1) (j := j+1) (k := 0) (by omega) (by omega) (by omega)).and
    (Definable.atom (S := N.square) f (n := d+1) (i := 0) (j := k+1) (by omega) (by omega)))
  apply meaning.congr
  intro env
  change (∃value, value = N.succDomain (env i) (env j) ∧ N.square.rel f value (env k)) ↔
    N.square.rel f (N.succDomain (env i) (env j)) (env k)
  exact ⟨fun ⟨_,same,holds⟩ => same ▸ holds,fun holds => ⟨_,rfl,holds⟩⟩

theorem recurrentColour_def (e f : A) {d i j : Nat} (hi : i < d) (hj : j < d) :
    N.square.Definable d (fun env => N.RecurrentColour e f (env i) (env j)) :=
  Definable.ex (Definable.ex (Definable.ex
    ((Definable.orderedPair (N := N) (n := d+3) (i := 2) (j := 1) (k := i+3)
      (by omega) (by omega) (by omega)).and
      ((N.nextOrdinal_def e (d := d+3) (i := j+3) (j := 0) (by omega) (by omega)).and
        (N.colourExtension_def f (d := d+3) (i := 2) (j := 0) (k := 1)
          (by omega) (by omega) (by omega))))))

theorem limitColour_def (trace : A) {d i j k : Nat} (hi : i < d) (hj : j < d) (hk : k < d) :
    N.square.Definable d (fun env => N.LimitColour trace (env i) (env j) (env k)) := by
  have code := Definable.ex ((Definable.orderedPair (N := N) (n := d+1)
    (i := j+1) (j := k+1) (k := 0) (by omega) (by omega) (by omega)).and
    (Definable.atom (S := N.square) trace (n := d+1) (i := 0) (j := 0) (by omega) (by omega)))
  apply ((Definable.mem (N := N) hk hi).and code).congr
  intro env
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨code,pair,holds⟩
    have same := (N.orderedPair_iff _ _ code).mp pair
    exact same ▸ holds
  · intro holds
    exact ⟨_,N.orderedPair_intro _ _,holds⟩

theorem goodColourExtension_def (e f limit : A) {d i j k : Nat}
    (hi : i < d) (hj : j < d) (hk : k < d) :
    N.square.Definable d (fun env => N.GoodColourExtension e f limit (env i) (env j) (env k)) := by
  have colours := Definable.all
    ((Definable.atom (S := N.square) limit (n := d+2) (i := 1) (j := 0)
      (by omega) (by omega)).implies
      (N.colourExtension_def f (d := d+2) (i := 1) (j := k+2) (k := 0)
        (by omega) (by omega) (by omega)))
  exact Definable.all ((Definable.subset (N := N) (n := d+1) (i := 0) (j := j+1)
    (by omega) (by omega)).implies
    ((N.ordinalSample_def e (d := d+1) (i := i+1) (j := 0) (by omega) (by omega)).implies colours))

theorem nextOrdinal_exists {e : A} (unbounded : N.UnboundedOrdinalClass e)
    {beta : V} (betaOrdinal : Ordinal N.mem beta) : ∃gamma, N.NextOrdinal e beta gamma := by
  obtain ⟨candidate,candidateOrdinal,above,member⟩ := unbounded beta betaOrdinal
  have described := (Definable.mem (N := N) (n := 2) (i := 1) (j := 0)
    (by decide) (by decide)).and
    (Definable.atom (S := N.square) e (n := 2) (i := 0) (j := 0) (by decide) (by decide))
  obtain ⟨gamma,ordinal,property,minimal⟩ := N.least_definable_ordinal [] beta described
    ⟨candidate,candidateOrdinal,above,member⟩
  exact ⟨gamma,ordinal,property.1,property.2,minimal⟩

theorem nextOrdinal_unique {e : A} {beta first second : V}
    (left : N.NextOrdinal e beta first) (right : N.NextOrdinal e beta second) : first = second := by
  rcases N.ordinal_compare left.1 right.1 with below | same | above
  · exact (right.2.2.2 first below ⟨left.2.1,left.2.2.1⟩).elim
  · exact same
  · exact (left.2.2.2 second above ⟨right.2.1,right.2.2.1⟩).elim

theorem recurrentColour_at_next {e f : A} {index gamma : V}
    (next : N.NextOrdinal e index gamma) (sample colour : V) :
    N.RecurrentColour e f (N.orderedPair sample colour) index ↔ N.ColourExtension f sample gamma colour := by
  constructor
  · rintro ⟨a,c,gamma',pair,other,holds⟩
    obtain ⟨sameA,sameC⟩ := OpenTuring.Logic.FirstOrder.Internal.orderedPair_injective pair
      (N.orderedPair_intro sample colour)
    have sameGamma := N.nextOrdinal_unique other next
    exact sameA ▸ sameC ▸ sameGamma ▸ holds
  · intro holds
    exact ⟨sample,colour,gamma,N.orderedPair_intro sample colour,next,holds⟩

theorem ordinalMembers_bounded {e : A} {a : V} (members : N.OrdinalMembers e a) :
    ∃bound, Ordinal N.mem bound ∧ ∀x, N.mem x a → N.mem x bound := by
  let height := N.operations.unionSet.union a
  have heightOrdinal : Ordinal N.mem height := N.ordinal_union a fun x member => (members x member).1
  refine ⟨N.succ height,N.ordinal_succ heightOrdinal,?_⟩
  intro x member
  have subset : Subset N.mem x height := fun y below =>
    (N.operations.unionSet.mem_union a y).mpr ⟨x,member,below⟩
  exact (N.mem_succ height x).mpr ((N.ordinal_subset_iff (members x member).1 heightOrdinal).mp subset)

end SquareContext
end OpenTuring.SquareRepresentation
