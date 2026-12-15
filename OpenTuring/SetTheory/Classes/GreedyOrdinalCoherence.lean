module
public import OpenTuring.SetTheory.Classes.GreedyOrdinalSyntax

/-! Least-extension attempts agree on their overlapping initial segments.
The proof minimizes an internal set of differences below a supplied ordinal.
It uses neither external well-foundedness nor a class-length recursion. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

theorem attempt_no_first_difference {e good : A} {a b gamma delta : V}
    (left : N.OrdinalAttempt e good a) (right : N.OrdinalAttempt e good b)
    (inLeft : N.mem gamma a) (notRight : ¬N.mem gamma b)
    (laterRight : N.mem delta b) (before : N.mem gamma delta)
    (agree : ∀x, N.mem x gamma → (N.mem x a ↔ N.mem x b)) : False := by
  have described := (Definable.mem (N := N) (n := 3) (i := 0) (j := 2)
    (by decide) (by decide)).and
    (Definable.mem (N := N) (n := 3) (i := 1) (j := 0) (by decide) (by decide))
  obtain ⟨first,firstOrdinal,firstProperty,minimal⟩ := N.least_definable_ordinal [b] gamma
    described ⟨delta,(right.1 delta laterRight).1,laterRight,before⟩
  change N.mem first b ∧ N.mem gamma first at firstProperty
  have gammaOrdinal := (left.1 gamma inLeft).1
  have prefixes : N.inter a gamma = N.inter b first := by
    apply N.operations.extensional
    intro x
    change N.mem x (N.inter a gamma) ↔ N.mem x (N.inter b first)
    rw [N.mem_inter,N.mem_inter]
    constructor
    · rintro ⟨inA,below⟩
      exact ⟨(agree x below).mp inA,firstOrdinal.transitive gamma firstProperty.2 x below⟩
    · rintro ⟨inB,below⟩
      rcases N.ordinal_compare (right.1 x inB).1 gammaOrdinal with earlier | same | later
      · exact ⟨(agree x earlier).mpr inB,earlier⟩
      · exact (notRight (same ▸ inB)).elim
      · exact (minimal x below ⟨inB,later⟩).elim
  have leftChoice := left.2 gamma inLeft
  have rightChoice := right.2 first firstProperty.1
  rw [prefixes] at leftChoice
  have same := N.leastExtension_unique leftChoice rightChoice
  exact firstOrdinal.not_mem_self (same ▸ firstProperty.2)

/-- Every point of one attempt below a point of another is already in the
second attempt. Both attempts are represented sets of internal ordinals. -/
theorem attempt_coherent {e good : A} {a b x y : V}
    (left : N.OrdinalAttempt e good a) (right : N.OrdinalAttempt e good b)
    (inLeft : N.mem x a) (inRight : N.mem y b) (before : N.mem x y) : N.mem x b := by
  classical
  apply Classical.byContradiction
  intro absent
  let differences := N.union₂ (N.difference a b) (N.difference b a)
  let bounded := N.inter differences y
  have subset : Subset N.mem bounded y := fun z hz => ((N.mem_inter differences y z).mp hz).2
  have xMember : N.mem x bounded := (N.mem_inter differences y x).mpr
    ⟨(N.mem_union₂ _ _ x).mpr (Or.inl ((N.mem_difference a b x).mpr ⟨inLeft,absent⟩)),before⟩
  have yOrdinal := (right.1 y inRight).1
  obtain ⟨first,inBound,least⟩ := yOrdinal.ordered.least bounded subset ⟨x,xMember⟩
  have firstParts := (N.mem_inter differences y first).mp inBound
  have firstOrdinal := yOrdinal.of_mem firstParts.2
  have noEarlier (z : V) (below : N.mem z first) : ¬N.mem z differences := by
    intro different
    have inBoundZ := (N.mem_inter differences y z).mpr
      ⟨different,yOrdinal.transitive first firstParts.2 z below⟩
    rcases least z inBoundZ with same | after
    · exact firstOrdinal.not_mem_self (same.symm ▸ below)
    · exact firstOrdinal.not_mem_self (firstOrdinal.transitive z below first after)
  have agree (z : V) (below : N.mem z first) : N.mem z a ↔ N.mem z b := by
    constructor
    · intro inA
      apply Classical.byContradiction
      intro notB
      exact noEarlier z below ((N.mem_union₂ _ _ z).mpr
        (Or.inl ((N.mem_difference a b z).mpr ⟨inA,notB⟩)))
    · intro inB
      apply Classical.byContradiction
      intro notA
      exact noEarlier z below ((N.mem_union₂ _ _ z).mpr
        (Or.inr ((N.mem_difference b a z).mpr ⟨inB,notA⟩)))
  rcases (N.mem_union₂ _ _ first).mp firstParts.1 with onlyA | onlyB
  · have parts := (N.mem_difference a b first).mp onlyA
    exact N.attempt_no_first_difference left right parts.1 parts.2 inRight firstParts.2 agree
  · have parts := (N.mem_difference b a first).mp onlyB
    rcases least x xMember with same | below
    · exact parts.2 (same.symm ▸ inLeft)
    · exact N.attempt_no_first_difference right left parts.1 parts.2 inLeft below
        (fun z hz => (agree z hz).symm)

/-- An attempt already contains every point of the generated class below any
of its own points. This is the initial-segment coherence needed by partition. -/
theorem attempt_prefix {e good : A} {a gamma : V}
    (attempt : N.OrdinalAttempt e good a) (member : N.mem gamma a) (x : V) :
    N.mem x (N.inter a gamma) ↔ N.GreedyOrdinal e good x ∧ N.mem x gamma := by
  rw [N.mem_inter]
  constructor
  · rintro ⟨inA,below⟩
    exact ⟨⟨a,attempt,inA⟩,below⟩
  · rintro ⟨⟨b,other,inB⟩,below⟩
    exact ⟨N.attempt_coherent other attempt inB member below,below⟩

end OpenTuring.SquareRepresentation.SquareContext
