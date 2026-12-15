module
public import OpenTuring.SetTheory.Classes.GreedyOrdinalSyntax
public import OpenTuring.SetTheory.Order.DefinableOrderType
public import OpenTuring.SetTheory.Order.OrderTypeExtension

/-! Internally indexed samples of an ordinal class. A sample is an internal
set with an actual order-isomorphism graph to the supplied internal ordinal.
For natural-number indices this gives the finite subsets used in partition
arguments, without replacing internal finiteness by an external list. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Arithmetic
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

def OrdinalSample (e : A) (n sample : V) : Prop :=
  N.OrdinalMembers e sample ∧ N.OrderType N.mem sample n

theorem ordinalSample_def (e : A) {d i j : Nat} (hi : i < d) (hj : j < d) :
    N.square.Definable d (fun env => N.OrdinalSample e (env i) (env j)) :=
  (N.ordinalMembers_def e hj).and
    (Definable.orderType (N := N) (R := fun _ => N.mem) Definable.membership_relation hj hj hi)

theorem ordinalSample_empty (e : A) : N.OrdinalSample e N.empty N.empty := by
  exact ⟨fun x member => (N.empty_mem x member).elim,N.empty,N.orderTypeWitness_empty⟩

theorem ordinalSample_zero_iff (e : A) (sample : V) :
    N.OrdinalSample e N.empty sample ↔ sample = N.empty := by
  constructor
  · rintro ⟨_,f,witness⟩
    apply (N.empty_unique sample).mp
    intro x member
    obtain ⟨y,value,_⟩ := witness.functionOn.1 x member
    exact N.empty_mem y ((witness.onto y).mpr ⟨x,value⟩)
  · rintro rfl
    exact N.ordinalSample_empty e

theorem ordinalSample_mono {e h : A} {n sample : V}
    (included : ∀x, N.square.rel h x x → N.square.rel e x x)
    (chosen : N.OrdinalSample h n sample) : N.OrdinalSample e n sample :=
  ⟨fun x member => ⟨(chosen.1 x member).1,included x (chosen.1 x member).2⟩,chosen.2⟩

theorem ordinalSample_append {e : A} {n sample gamma : V}
    (chosen : N.OrdinalSample e n sample) (gammaOrdinal : Ordinal N.mem gamma)
    (gammaInClass : N.square.rel e gamma gamma)
    (above : ∀x, N.mem x sample → N.mem x gamma) :
    N.OrdinalSample e (N.succ n) (N.succDomain sample gamma) := by
  obtain ⟨members,f,witness⟩ := chosen
  refine ⟨?_,N.adjoinValue f gamma n,N.orderTypeWitness_append witness gammaOrdinal above⟩
  intro x member
  rcases (N.mem_succDomain sample gamma x).mp member with old | same
  · exact members x old
  · exact same ▸ ⟨gammaOrdinal,gammaInClass⟩

/-- A successor-sized internal sample has a last point and an internal
predecessor sample. The restriction of the given order-type graph is the
actual witness for the predecessor. -/
theorem ordinalSample_succ {e : A} {n sample : V}
    (chosen : N.OrdinalSample e (N.succ n) sample) :
    ∃prior gamma, N.OrdinalSample e n prior ∧ Ordinal N.mem gamma ∧
      N.square.rel e gamma gamma ∧ (∀x, N.mem x prior → N.mem x gamma) ∧
        sample = N.succDomain prior gamma := by
  obtain ⟨members,f,witness⟩ := chosen
  have nMember : N.mem n (N.succ n) := (N.mem_succ n n).mpr (Or.inr rfl)
  have nOrdinal := witness.ordinal.of_mem nMember
  obtain ⟨gamma,lastValue⟩ := (witness.onto n).mp nMember
  have gammaMember := SetRecursion.at_domain witness.functionOn lastValue
  have gammaOrdinal := (members gamma gammaMember).1
  let prior := N.inter sample gamma
  let graph := N.restrictGraph f prior
  have restriction := N.restricts_canonical f prior
  have contained : Subset N.mem prior sample := fun x member => ((N.mem_inter sample gamma x).mp member).1
  have below : ∀x, N.mem x prior → N.mem x gamma := fun x member =>
    ((N.mem_inter sample gamma x).mp member).2
  have graphValues {x k : V} : At N.mem graph x k ↔ N.mem x prior ∧ At N.mem f x k :=
    Restricts.value restriction
  have onto : N.IsRange graph n := by
    intro k
    constructor
    · intro member
      obtain ⟨x,value⟩ := (witness.onto k).mp ((N.mem_succ n k).mpr (Or.inl member))
      have inSample := SetRecursion.at_domain witness.functionOn value
      have before := (witness.order x gamma k n value lastValue).mpr member
      exact ⟨x,graphValues.mpr ⟨(N.mem_inter sample gamma x).mpr ⟨inSample,before⟩,value⟩⟩
    · rintro ⟨x,value⟩
      have original := graphValues.mp value
      exact (witness.order x gamma k n original.2 lastValue).mp (below x original.1)
  refine ⟨prior,gamma,⟨fun x member => members x (contained x member),graph,nOrdinal,
    Restricts.function witness.functionOn contained restriction,onto,?_⟩,
    gammaOrdinal,(members gamma gammaMember).2,below,?_⟩
  · intro x y k l first second
    exact witness.order x y k l (graphValues.mp first).2 (graphValues.mp second).2
  · apply N.operations.extensional
    intro x
    change N.mem x sample ↔ N.mem x (N.succDomain prior gamma)
    rw [N.mem_succDomain]
    constructor
    · intro member
      obtain ⟨k,value,_⟩ := witness.functionOn.1 x member
      rcases (N.mem_succ n k).mp ((witness.onto k).mpr ⟨x,value⟩) with before | same
      · exact Or.inl ((N.mem_inter sample gamma x).mpr
          ⟨member,(witness.order x gamma k n value lastValue).mpr before⟩)
      · subst k
        rcases N.ordinal_compare (members x member).1 gammaOrdinal with below | equal | above
        · exact (nOrdinal.not_mem_self ((witness.order x gamma n n value lastValue).mp below)).elim
        · exact Or.inr equal
        · exact (nOrdinal.not_mem_self ((witness.order gamma x n n lastValue value).mp above)).elim
    · rintro (inPrior | same)
      · exact contained x inPrior
      · exact same ▸ gammaMember

end OpenTuring.SquareRepresentation.SquareContext
