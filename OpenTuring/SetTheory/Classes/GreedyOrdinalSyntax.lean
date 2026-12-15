module
public import OpenTuring.SetTheory.Rank.RankCollection

/-! First-order definitions for least-extension attempts along an ordinal
class. Attempts and all their initial segments are internal sets. These
definitions use finitely many represented class parameters and do not posit
a class recursion principle. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
variable {A : Type u} {V : Type v} {M : Algebra A}

namespace Definable
variable {N : SquareContext M V}

theorem intersection {n i j k : Nat} (hi : i < n) (hj : j < n) (hk : k < n) :
    N.square.Definable n (fun env => env k = N.inter (env i) (env j)) := by
  have meaning := Definable.all ((mem (N := N) (n := n+1) (i := 0) (j := k+1)
    (by omega) (by omega)).iff
    ((mem (N := N) (n := n+1) (i := 0) (j := i+1) (by omega) (by omega)).and
      (mem (N := N) (n := n+1) (i := 0) (j := j+1) (by omega) (by omega))))
  apply meaning.congr
  intro env
  constructor
  · intro spec
    exact N.operations.extensional _ _ fun x => (spec x).trans (N.mem_inter _ _ x).symm
  · intro same
    change ∀x, N.mem x (env k) ↔ N.mem x (env i) ∧ N.mem x (env j)
    rw [same]
    exact N.mem_inter _ _

end Definable

namespace SquareContext
variable (N : SquareContext M V)

def OrdinalMembers (e : A) (a : V) : Prop :=
  ∀x, N.mem x a → Ordinal N.mem x ∧ N.square.rel e x x

def ExtensionStep (e good : A) (a gamma : V) : Prop :=
  Ordinal N.mem gamma ∧ N.square.rel e gamma gamma ∧
    (∀x, N.mem x a → N.mem x gamma) ∧ N.square.rel good a gamma

def LeastExtension (e good : A) (a gamma : V) : Prop :=
  N.ExtensionStep e good a gamma ∧
    ∀earlier, N.mem earlier gamma → ¬N.ExtensionStep e good a earlier

def OrdinalAttempt (e good : A) (a : V) : Prop :=
  N.OrdinalMembers e a ∧
    ∀gamma, N.mem gamma a → N.LeastExtension e good (N.inter a gamma) gamma

def GreedyOrdinal (e good : A) (gamma : V) : Prop :=
  ∃a, N.OrdinalAttempt e good a ∧ N.mem gamma a

theorem ordinalMembers_def (e : A) {n i : Nat} (hi : i < n) :
    N.square.Definable n (fun env => N.OrdinalMembers e (env i)) :=
  Definable.boundedAll hi _ ((Definable.ordinal (N := N) (n := n+1) (i := 0)
    (by omega)).and (Definable.atom (S := N.square) e (n := n+1) (i := 0) (j := 0)
      (by omega) (by omega)))

theorem extensionStep_def (e good : A) {n i j : Nat} (hi : i < n) (hj : j < n) :
    N.square.Definable n (fun env => N.ExtensionStep e good (env i) (env j)) :=
  (Definable.ordinal (N := N) hj).and
    ((Definable.atom (S := N.square) e hj hj).and
      ((Definable.boundedAll hi _ (Definable.mem (N := N) (n := n+1) (i := 0) (j := j+1)
        (by omega) (by omega))).and (Definable.atom (S := N.square) good hi hj)))

theorem leastExtension_def (e good : A) {n i j : Nat} (hi : i < n) (hj : j < n) :
    N.square.Definable n (fun env => N.LeastExtension e good (env i) (env j)) :=
  (N.extensionStep_def e good hi hj).and
    (Definable.boundedAll hj _ (N.extensionStep_def e good (n := n+1) (i := i+1) (j := 0)
      (by omega) (by omega)).not)

theorem ordinalAttempt_def (e good : A) {n i : Nat} (hi : i < n) :
    N.square.Definable n (fun env => N.OrdinalAttempt e good (env i)) := by
  have atPoint := Definable.ex ((Definable.intersection (N := N) (n := n+2)
    (i := i+2) (j := 1) (k := 0) (by omega) (by omega) (by omega)).and
    (N.leastExtension_def e good (n := n+2) (i := 0) (j := 1) (by omega) (by omega)))
  apply ((N.ordinalMembers_def e hi).and (Definable.boundedAll hi _ atPoint)).congr
  intro env
  apply and_congr Iff.rfl
  apply forall_congr'
  intro gamma
  apply imp_congr Iff.rfl
  exact ⟨fun ⟨a,eq,least⟩ => eq ▸ least,fun least => ⟨_,rfl,least⟩⟩

theorem greedyOrdinal_def (e good : A) {n i : Nat} (hi : i < n) :
    N.square.Definable n (fun env => N.GreedyOrdinal e good (env i)) :=
  Definable.ex ((N.ordinalAttempt_def e good (n := n+1) (i := 0) (by omega)).and
    (Definable.mem (N := N) (n := n+1) (i := i+1) (j := 0) (by omega) (by omega)))

theorem leastExtension_exists {e good : A} {a : V}
    (existsStep : ∃gamma, N.ExtensionStep e good a gamma) :
    ∃gamma, N.LeastExtension e good a gamma := by
  obtain ⟨gamma,step⟩ := existsStep
  obtain ⟨first,_,property,minimal⟩ := N.least_definable_ordinal [] a
    (N.extensionStep_def e good (n := 2) (i := 1) (j := 0) (by decide) (by decide))
    ⟨gamma,step.1,step⟩
  exact ⟨first,property,minimal⟩

theorem leastExtension_unique {e good : A} {a first second : V}
    (left : N.LeastExtension e good a first) (right : N.LeastExtension e good a second) :
    first = second := by
  rcases N.ordinal_compare left.1.1 right.1.1 with below | same | above
  · exact (right.2 first below left.1).elim
  · exact same
  · exact (left.2 second above right.1).elim

theorem greedyOrdinal_ordinal {e good : A} {gamma : V}
    (member : N.GreedyOrdinal e good gamma) : Ordinal N.mem gamma := by
  obtain ⟨a,attempt,member⟩ := member
  exact (attempt.1 gamma member).1

end SquareContext
end OpenTuring.SquareRepresentation
