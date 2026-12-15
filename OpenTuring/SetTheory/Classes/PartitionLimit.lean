module
public import OpenTuring.SetTheory.Classes.PartitionSyntax

/-! Coherent recurrence constructs a limiting colour on predecessor samples.
One test set of pair indices controls all samples of any supplied internal
set simultaneously, which supplies the strict extensions used by the
least-attempt construction. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

theorem recurrentColours_later {e f b trace : A}
    (unbounded : N.UnboundedOrdinalClass e)
    (relation : ∀code index, N.square.rel b code index ↔ N.RecurrentColour e f code index)
    (recurrent : N.RecurrentTrace b trace) (tests palette beta : V)
    (betaOrdinal : Ordinal N.mem beta) :
    ∃gamma, Ordinal N.mem gamma ∧ N.mem beta gamma ∧ N.square.rel e gamma gamma ∧
      ∀sample, N.mem sample tests → ∀colour, N.mem colour palette →
        (N.square.rel trace (N.orderedPair sample colour) (N.orderedPair sample colour) ↔
          N.ColourExtension f sample gamma colour) := by
  obtain ⟨index,indexOrdinal,beyond,agreement⟩ :=
    recurrent (N.PairBound tests palette) beta betaOrdinal
  obtain ⟨gamma,next⟩ := N.nextOrdinal_exists unbounded indexOrdinal
  refine ⟨gamma,next.1,next.1.transitive index next.2.1 beta beyond,next.2.2.1,?_⟩
  intro sample inTests colour inPalette
  exact (agreement (N.orderedPair sample colour) (N.in_pairBound inTests inPalette)).trans
    ((relation _ _).trans (N.recurrentColour_at_next next sample colour))

/-- A successor colouring has a limiting predecessor colouring. Every
represented set of class members has a later point realizing all these
limiting colours on its predecessor samples at once. -/
theorem limit_colouring (closed : N.ClassComprehension) (recurrence : N.CoherentRecurrence)
    {e f : A} {n palette : V} (unbounded : N.UnboundedOrdinalClass e)
    (colouring : N.ClassColouring e f (N.succ n) palette) :
    ∃limit, N.ClassColouring e limit n palette ∧
      ∀a, N.OrdinalMembers e a → ∃gamma, Ordinal N.mem gamma ∧
        N.square.rel e gamma gamma ∧ (∀x, N.mem x a → N.mem x gamma) ∧
          N.GoodColourExtension e f limit n a gamma := by
  obtain ⟨b,relation⟩ := closed.binary (N.recurrentColour_def e f (d := 2) (i := 0) (j := 1)
    (by decide) (by decide))
  obtain ⟨trace,recurrent⟩ := recurrence b
  obtain ⟨limit,limitReading⟩ := closed.withParameters [palette]
    (N.limitColour_def trace (d := 3) (i := 2) (j := 0) (k := 1)
      (by decide) (by decide) (by decide))
  change ∀sample colour, N.square.rel limit sample colour ↔
    N.LimitColour trace palette sample colour at limitReading
  refine ⟨limit,?_,?_⟩
  · intro sample chosen
    obtain ⟨bound,boundOrdinal,bounds⟩ := N.ordinalMembers_bounded chosen.1
    obtain ⟨gamma,gammaOrdinal,beyond,inClass,agreement⟩ := N.recurrentColours_later
      unbounded relation recurrent (N.singleton sample) palette bound boundOrdinal
    have above (x : V) (member : N.mem x sample) : N.mem x gamma :=
      gammaOrdinal.transitive bound beyond x (bounds x member)
    have extended := N.ordinalSample_append chosen gammaOrdinal inClass above
    obtain ⟨colour,inPalette,actual,unique⟩ := colouring _ extended
    have inTests := (N.mem_singleton sample sample).mpr rfl
    refine ⟨colour,inPalette,(limitReading sample colour).mpr
      ⟨inPalette,(agreement sample inTests colour inPalette).mpr actual⟩,?_⟩
    intro other otherInPalette limitValue
    exact unique other otherInPalette ((agreement sample inTests other otherInPalette).mp
      ((limitReading sample other).mp limitValue).2)
  · intro a members
    obtain ⟨bound,boundOrdinal,bounds⟩ := N.ordinalMembers_bounded members
    obtain ⟨gamma,gammaOrdinal,beyond,inClass,agreement⟩ := N.recurrentColours_later
      unbounded relation recurrent (N.power a) palette bound boundOrdinal
    refine ⟨gamma,gammaOrdinal,inClass,
      fun x member => gammaOrdinal.transitive bound beyond x (bounds x member),?_⟩
    intro sample contained _ colour limitValue
    have value := (limitReading sample colour).mp limitValue
    exact (agreement sample ((N.mem_power a sample).mpr contained) colour value.1).mp value.2

end OpenTuring.SquareRepresentation.SquareContext
