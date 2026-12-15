module
public import OpenTuring.SetTheory.Classes.PartitionLimit
public import OpenTuring.SetTheory.Classes.GreedyOrdinals

/-! The class partition property at zero and its uniform successor step.
The successor argument holds at an arbitrary internal ordinal-size index.
Only the final corollary iterates it over external natural numerals; no
unrestricted induction over class-quantifying predicates is assumed. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

theorem end_homogeneous (closed : N.ClassComprehension) (recurrence : N.CoherentRecurrence)
    {e f : A} {n palette : V} (unbounded : N.UnboundedOrdinalClass e)
    (colouring : N.ClassColouring e f (N.succ n) palette) :
    ∃h limit, N.UnboundedOrdinalClass h ∧
      (∀x, N.square.rel h x x → N.square.rel e x x) ∧ N.ClassColouring e limit n palette ∧
        ∀sample gamma, N.OrdinalSample h n sample → N.square.rel h gamma gamma →
          (∀x, N.mem x sample → N.mem x gamma) →
            ∀colour, N.square.rel limit sample colour → N.ColourExtension f sample gamma colour := by
  obtain ⟨limit,limitColours,extensions⟩ := N.limit_colouring closed recurrence unbounded colouring
  obtain ⟨good,goodReading⟩ := closed.withParameters [n]
    (N.goodColourExtension_def e f limit (d := 3) (i := 2) (j := 0) (k := 1)
      (by decide) (by decide) (by decide))
  change ∀a gamma, N.square.rel good a gamma ↔ N.GoodColourExtension e f limit n a gamma at goodReading
  obtain ⟨h,hReading⟩ := closed.unary (N.greedyOrdinal_def e good (n := 2) (i := 0) (by decide))
  have extension (a : V) (members : N.OrdinalMembers e a) : ∃gamma, N.ExtensionStep e good a gamma := by
    obtain ⟨gamma,ordinal,inClass,above,works⟩ := extensions a members
    exact ⟨gamma,ordinal,inClass,above,(goodReading a gamma).mpr works⟩
  have included (x : V) (member : N.square.rel h x x) : N.square.rel e x x := by
    obtain ⟨a,attempt,inA⟩ := (hReading x).mp member
    exact (attempt.1 x inA).2
  refine ⟨h,limit,?_,included,limitColours,?_⟩
  · intro beta ordinal
    obtain ⟨gamma,member,beyond⟩ := N.greedyOrdinal_unbounded extension beta ordinal
    exact ⟨gamma,N.greedyOrdinal_ordinal member,beyond,(hReading gamma).mpr member⟩
  · intro sample gamma chosen inClass above colour limitValue
    obtain ⟨a,attempt,inA⟩ := (hReading gamma).mp inClass
    have contained : Subset N.mem sample (N.inter a gamma) := by
      intro x member
      exact (N.attempt_prefix attempt inA x).mpr
        ⟨(hReading x).mp (chosen.1 x member).2,above x member⟩
    have atGamma := attempt.2 gamma inA
    have goodAtGamma := (goodReading (N.inter a gamma) gamma).mp atGamma.1.2.2.2
    exact goodAtGamma sample contained (N.ordinalSample_mono included chosen) colour limitValue

theorem partition_zero : N.PartitionProperty N.empty := by
  intro e f palette unbounded colouring
  obtain ⟨colour,inPalette,value,_⟩ := colouring N.empty (N.ordinalSample_empty e)
  refine ⟨e,colour,unbounded,fun _ member => member,inPalette,?_⟩
  intro sample chosen
  have same := (N.ordinalSample_zero_iff e sample).mp chosen
  exact same ▸ value

/-- The partition property passes to the successor of any internal index.
Class comprehension and coherent recurrence are the two extra capabilities
beyond the existing set-context schemas. -/
theorem partition_succ (closed : N.ClassComprehension) (recurrence : N.CoherentRecurrence)
    {n : V} (previous : N.PartitionProperty n) : N.PartitionProperty (N.succ n) := by
  intro e f palette unbounded colouring
  obtain ⟨initial,limit,initialUnbounded,initialIncluded,limitColours,endHomogeneous⟩ :=
    N.end_homogeneous closed recurrence unbounded colouring
  have restricted : N.ClassColouring initial limit n palette :=
    fun sample chosen => limitColours sample (N.ordinalSample_mono initialIncluded chosen)
  obtain ⟨h,colour,hUnbounded,hIncluded,inPalette,homogeneous⟩ :=
    previous initial limit palette initialUnbounded restricted
  refine ⟨h,colour,hUnbounded,fun x member => initialIncluded x (hIncluded x member),inPalette,?_⟩
  intro sample chosen
  obtain ⟨prior,gamma,priorChosen,_,gammaInClass,above,shape⟩ := N.ordinalSample_succ chosen
  rw [shape]
  exact endHomogeneous prior gamma (N.ordinalSample_mono hIncluded priorChosen)
    (hIncluded gamma gammaInClass) above colour (homogeneous prior priorChosen)

/-- External finite iteration of the uniform successor theorem. This does
not assert the class-quantifying property for every internal natural. -/
theorem partition_numeral (closed : N.ClassComprehension) (recurrence : N.CoherentRecurrence)
    (n : Nat) : N.PartitionProperty (N.numeral n) := by
  induction n with
  | zero => exact N.partition_zero
  | succ n ih => exact N.partition_succ closed recurrence ih

end OpenTuring.SquareRepresentation.SquareContext
