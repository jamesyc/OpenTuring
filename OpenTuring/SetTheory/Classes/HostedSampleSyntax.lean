module
public import OpenTuring.SetTheory.Classes.OrdinalClosedClass
public import OpenTuring.SetTheory.Classes.PartitionSyntax

/-! Formula witnesses for host-contained ordinal samples and their least
ordinal bounds. All displayed quantifiers range over internal sets. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
variable {A : Type u} {V : Type v} {M : Algebra A}

namespace Definable
variable {N : SquareContext M V}

theorem orderTypeWitness {d i j k : Nat} (hi : i < d) (hj : j < d) (hk : k < d) :
    N.square.Definable d (fun env => N.OrderTypeWitness N.mem (env i) (env j) (env k)) := by
  have order := Definable.all (Definable.all (Definable.all (Definable.all
    ((graphValue (N := N) (n := d+4) (i := k+4) (j := 3) (k := 1)
      (by omega) (by omega) (by omega)).implies
      ((graphValue (N := N) (n := d+4) (i := k+4) (j := 2) (k := 0)
        (by omega) (by omega) (by omega)).implies
        ((mem (N := N) (n := d+4) (i := 3) (j := 2) (by omega) (by omega)).iff
          (mem (N := N) (n := d+4) (i := 1) (j := 0) (by omega) (by omega))))))))
  apply ((ordinal (N := N) hj).and
    ((functionOn (N := N) hk hi).and ((range (N := N) hk hj).and order))).congr
  intro env
  exact ⟨fun ⟨ordinal,function,onto,order⟩ => ⟨ordinal,function,onto,order⟩,
    fun witness => ⟨witness.ordinal,witness.functionOn,witness.onto,witness.order⟩⟩

end Definable

namespace SquareContext
variable (N : SquareContext M V)

theorem hostedOrdinalSample_def (host e : A) {d i j : Nat} (hi : i < d) (hj : j < d) :
    N.square.Definable d (fun env => N.HostedOrdinalSample host e (env i) (env j)) :=
  (N.ordinalMembers_def e hj).and ((Definable.atom (S := N.square) host hj hj).and
    (Definable.ex ((Definable.atom (S := N.square) host (n := d+1) (i := 0) (j := 0)
      (by omega) (by omega)).and
      (Definable.orderTypeWitness (N := N) (d := d+1) (i := j+1) (j := i+1) (k := 0)
        (by omega) (by omega) (by omega)))))

def HostedSamplesBelow (host e : A) (n bound : V) : Prop :=
  ∃sample, N.HostedOrdinalSample host e n sample ∧ Subset N.mem sample bound

def LeastSampleBound (host e : A) (n bound : V) : Prop :=
  Ordinal N.mem bound ∧ N.HostedSamplesBelow host e n bound ∧
    ∀earlier, N.mem earlier bound → ¬N.HostedSamplesBelow host e n earlier

theorem hostedSamplesBelow_def (host e : A) {d i j : Nat} (hi : i < d) (hj : j < d) :
    N.square.Definable d (fun env => N.HostedSamplesBelow host e (env i) (env j)) :=
  Definable.ex ((N.hostedOrdinalSample_def host e (d := d+1) (i := i+1) (j := 0)
    (by omega) (by omega)).and
    (Definable.subset (N := N) (n := d+1) (i := 0) (j := j+1) (by omega) (by omega)))

theorem leastSampleBound_def (host e : A) {d i j : Nat} (hi : i < d) (hj : j < d) :
    N.square.Definable d (fun env => N.LeastSampleBound host e (env i) (env j)) :=
  (Definable.ordinal (N := N) hj).and ((N.hostedSamplesBelow_def host e hi hj).and
    (Definable.boundedAll hj _ (N.hostedSamplesBelow_def host e (d := d+1) (i := i+1) (j := 0)
      (by omega) (by omega)).not))

theorem leastSampleBound_unique {host e : A} {n first second : V}
    (left : N.LeastSampleBound host e n first) (right : N.LeastSampleBound host e n second) :
    first = second := by
  rcases N.ordinal_compare left.1 right.1 with below | same | above
  · exact (right.2.2 first below left.2.1).elim
  · exact same
  · exact (left.2.2 second above right.2.1).elim

end SquareContext
end OpenTuring.SquareRepresentation
