module
public import OpenTuring.SetTheory.Classes.OrdinalSamples

/-! The elementary closure needed to keep finite ordinal samples and their
enumerating graphs inside a selected class. Constructibility is a separate
client; these results also apply to other classes with the same operations. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

structure OrdinalClosedClass (c : A) : Prop where
  ordinals : ∀x, Ordinal N.mem x → N.square.rel c x x
  pairs : ∀x y, N.square.rel c x x → N.square.rel c y y →
    N.square.rel c (N.operations.pairs.pair x y) (N.operations.pairs.pair x y)
  unions : ∀x, N.square.rel c x x →
    N.square.rel c (N.operations.unionSet.union x) (N.operations.unionSet.union x)

namespace OrdinalClosedClass
variable {N} {c : A} (closed : N.OrdinalClosedClass c)
include closed

theorem empty : N.square.rel c N.empty N.empty := closed.ordinals _ N.ordinal_empty

theorem singleton {x : V} (member : N.square.rel c x x) :
    N.square.rel c (N.singleton x) (N.singleton x) := closed.pairs x x member member

theorem union₂ {x y : V} (left : N.square.rel c x x) (right : N.square.rel c y y) :
    N.square.rel c (N.union₂ x y) (N.union₂ x y) :=
  closed.unions _ (closed.pairs x y left right)

theorem orderedPair {x y : V} (left : N.square.rel c x x) (right : N.square.rel c y y) :
    N.square.rel c (N.orderedPair x y) (N.orderedPair x y) :=
  closed.pairs _ _ (closed.singleton left) (closed.pairs x y left right)

theorem adjoin {a x : V} (set : N.square.rel c a a) (member : N.square.rel c x x) :
    N.square.rel c (N.succDomain a x) (N.succDomain a x) :=
  closed.union₂ set (closed.singleton member)

theorem adjoinValue {graph x y : V} (old : N.square.rel c graph graph)
    (first : N.square.rel c x x) (second : N.square.rel c y y) :
    N.square.rel c (N.adjoinValue graph x y) (N.adjoinValue graph x y) :=
  closed.union₂ old (closed.singleton (closed.orderedPair first second))

end OrdinalClosedClass

def HostedOrdinalSample (host e : A) (n sample : V) : Prop :=
  N.OrdinalMembers e sample ∧ N.square.rel host sample sample ∧
    ∃graph, N.square.rel host graph graph ∧ N.OrderTypeWitness N.mem sample n graph

theorem hostedOrdinalSample_sample {host e : A} {n sample : V}
    (chosen : N.HostedOrdinalSample host e n sample) : N.OrdinalSample e n sample := by
  obtain ⟨members,_,graph,_,witness⟩ := chosen
  exact ⟨members,graph,witness⟩

theorem hostedOrdinalSample_empty {host : A} (closed : N.OrdinalClosedClass host) (e : A) :
    N.HostedOrdinalSample host e N.empty N.empty :=
  ⟨fun x member => (N.empty_mem x member).elim,closed.empty,N.empty,closed.empty,N.orderTypeWitness_empty⟩

theorem hostedOrdinalSample_append {host e : A} {n sample gamma : V}
    (closed : N.OrdinalClosedClass host) (chosen : N.HostedOrdinalSample host e n sample)
    (gammaOrdinal : Ordinal N.mem gamma) (gammaInClass : N.square.rel e gamma gamma)
    (above : ∀x, N.mem x sample → N.mem x gamma) :
    N.HostedOrdinalSample host e (N.succ n) (N.succDomain sample gamma) := by
  obtain ⟨members,inHost,graph,graphInHost,witness⟩ := chosen
  have gammaInHost := closed.ordinals gamma gammaOrdinal
  refine ⟨?_,closed.adjoin inHost gammaInHost,N.adjoinValue graph gamma n,
    closed.adjoinValue graphInHost gammaInHost (closed.ordinals n witness.ordinal),
    N.orderTypeWitness_append witness gammaOrdinal above⟩
  intro x member
  rcases (N.mem_succDomain sample gamma x).mp member with old | same
  · exact members x old
  · exact same ▸ ⟨gammaOrdinal,gammaInClass⟩

end OpenTuring.SquareRepresentation.SquareContext
