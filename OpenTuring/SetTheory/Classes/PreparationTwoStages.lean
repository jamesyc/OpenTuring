module
public import OpenTuring.SetTheory.Classes.PreparationSections

/-! Two successive uses of the ordinal-class partition property.
For any represented family of partial functions, the final ordinal has
actual set witnesses for both homogeneities and both internally unbounded
finite-sample requirements. The second palette is formed only after the
dividing ordinal has been selected. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Arithmetic
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

theorem preparation_two_stages (closed : N.ClassComprehension)
    {host q familyF familyI : A} (hostClosed : N.OrdinalClosedClass host)
    {w n palette : V} (omega : Omega N.mem w) (partition : N.PartitionProperty (N.succ n))
    (bounded : ∀u, Ordinal N.mem u → ∃bound, ∀z, N.square.rel q u z → N.mem z bound)
    (functionsF : N.FunctionFamily familyF) (functionsI : N.FunctionFamily familyI) :
    ∃delta f table, Ordinal N.mem delta ∧ delta ≠ N.empty ∧
      N.square.rel familyF delta f ∧ N.square.rel familyI delta table ∧
        N.GoodPreparation host q w n palette delta f table := by
  obtain ⟨e,eReading,eUnbounded⟩ := N.nonzeroOrdinals_class closed
  have nonzero (x : V) (member : N.square.rel e x x) := ((eReading x).mp member).2
  obtain ⟨first,firstReading⟩ := closed.withParameters [n,palette]
    (N.firstColour_def e familyF (d := 4) (i := 2) (j := 3) (k := 0) (l := 1)
      (by decide) (by decide) (by decide) (by decide))
  change ∀sample colour, N.square.rel first sample colour ↔
    N.FirstColour e familyF n palette sample colour at firstReading
  obtain ⟨h₁,c₁,h₁Unbounded,h₁Included,_,h₁Homogeneous⟩ := partition e first
    (N.succDomain palette palette) eUnbounded
      (N.firstColour_colouring nonzero functionsF firstReading)
  have h₁Ordinal (x : V) (member : N.square.rel h₁ x x) :=
    ((eReading x).mp (h₁Included x member)).1
  have h₁Nonzero (x : V) (member : N.square.rel h₁ x x) := nonzero x (h₁Included x member)
  obtain ⟨lambda₁,lambda₁Ordinal,samples₁⟩ := N.hostedSamples_common_bound hostClosed h₁Unbounded omega
  obtain ⟨u₀,u₀Ordinal,u₀Above,u₀Member⟩ := h₁Unbounded lambda₁ lambda₁Ordinal
  obtain ⟨bound,admittedBound⟩ := bounded u₀ u₀Ordinal
  obtain ⟨above,aboveReading,aboveUnbounded⟩ := N.ordinalClass_above closed h₁Unbounded u₀Ordinal
  have aboveNonzero (x : V) (member : N.square.rel above x x) :=
    h₁Nonzero x ((aboveReading x).mp member).1
  obtain ⟨second,secondReading⟩ := closed.withParameters [n,u₀,bound]
    (N.secondColour_def above familyI q (d := 5) (i := 2) (j := 3) (k := 4) (l := 0) (m := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide))
  change ∀sample colour, N.square.rel second sample colour ↔
    N.SecondColour above familyI q n u₀ bound sample colour at secondReading
  obtain ⟨h₂,c₂,h₂Unbounded,h₂Included,_,h₂Homogeneous⟩ := partition above second
    (N.power bound) aboveUnbounded
      (N.secondColour_colouring aboveNonzero functionsI secondReading)
  obtain ⟨lambda₂,lambda₂Ordinal,samples₂⟩ := N.hostedSamples_common_bound hostClosed h₂Unbounded omega
  obtain ⟨delta,deltaOrdinal,deltaAbove,deltaMember⟩ := h₂Unbounded lambda₂ lambda₂Ordinal
  have deltaAboveClass := h₂Included delta deltaMember
  have deltaH₁ := ((aboveReading delta).mp deltaAboveClass).1
  have u₀Below := ((aboveReading delta).mp deltaAboveClass).2
  have deltaNonzero := h₁Nonzero delta deltaH₁
  obtain ⟨f,selectedF,functionF,_⟩ := functionsF delta deltaOrdinal deltaNonzero
  obtain ⟨table,selectedI,functionI,_⟩ := functionsI delta deltaOrdinal deltaNonzero
  obtain ⟨s₁,s₁Reading⟩ := N.classSection_exists h₁ delta
  obtain ⟨s₂,s₂Reading⟩ := N.classSection_exists h₂ delta
  have s₁Ordinal (x : V) (member : N.mem x s₁) := h₁Ordinal x ((s₁Reading x).mp member).2
  have s₂InH₁ (x : V) (member : N.mem x s₂) :=
    ((aboveReading x).mp (h₂Included x ((s₂Reading x).mp member).2)).1
  have firstAt (sample : V) (subset : Subset N.mem sample s₁) (type : N.OrderType N.mem sample n) :
      N.FunctionColour palette f sample c₁ := by
    have chosen : N.OrdinalSample h₁ n sample :=
      ⟨fun x member => ⟨s₁Ordinal x (subset x member),((s₁Reading x).mp (subset x member)).2⟩,type⟩
    have earlier (x : V) (member : N.mem x sample) := ((s₁Reading x).mp (subset x member)).1
    have colour := h₁Homogeneous _ (N.ordinalSample_append chosen deltaOrdinal deltaH₁ earlier)
    exact N.firstColour_at_last (N.ordinalSample_mono h₁Included chosen) deltaOrdinal
      (h₁Included delta deltaH₁) earlier functionsF deltaNonzero selectedF ((firstReading _ _).mp colour)
  have secondAt (sample : V) (subset : Subset N.mem sample s₂) (type : N.OrderType N.mem sample n) :
      N.AdmittedPart q u₀ bound table sample c₂ := by
    have chosen : N.OrdinalSample h₂ n sample :=
      ⟨fun x member => ⟨h₁Ordinal x (s₂InH₁ x (subset x member)),
        ((s₂Reading x).mp (subset x member)).2⟩,type⟩
    have earlier (x : V) (member : N.mem x sample) := ((s₂Reading x).mp (subset x member)).1
    have colour := h₂Homogeneous _ (N.ordinalSample_append chosen deltaOrdinal deltaMember earlier)
    exact N.secondColour_at_last (N.ordinalSample_mono h₂Included chosen) deltaOrdinal
      deltaAboveClass earlier functionsI deltaNonzero selectedI ((secondReading _ _).mp colour)
  refine ⟨delta,f,table,deltaOrdinal,deltaNonzero,selectedF,selectedI,s₁,s₂,u₀,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun x member => ((s₁Reading x).mp member).1
  · intro x member
    exact ⟨s₁Ordinal x member,h₁Nonzero x ((s₁Reading x).mp member).2⟩
  · exact (s₁Reading u₀).mpr ⟨u₀Below,u₀Member⟩
  · apply N.longHostedSamples_of_bound samples₁
    intro x inClass inBound
    have beforeU₀ := u₀Ordinal.transitive lambda₁ u₀Above x inBound
    exact (N.mem_inter s₁ u₀ x).mpr
      ⟨(s₁Reading x).mpr ⟨deltaOrdinal.transitive u₀ u₀Below x beforeU₀,inClass⟩,beforeU₀⟩
  · intro sample sample' colour colour' included type included' type' value inPalette value' inPalette'
    have same := N.functionColour_unique functionF (Or.inl ⟨inPalette,value⟩)
      (firstAt sample included type)
    have same' := N.functionColour_unique functionF (Or.inl ⟨inPalette',value'⟩)
      (firstAt sample' included' type')
    exact same.trans same'.symm
  · intro x member
    have h₂Member := ((s₂Reading x).mp member).2
    exact ⟨(s₁Reading x).mpr ⟨((s₂Reading x).mp member).1,s₂InH₁ x member⟩,
      ((aboveReading x).mp (h₂Included x h₂Member)).2⟩
  · apply N.longHostedSamples_of_bound samples₂
    intro x inClass inBound
    exact (s₂Reading x).mpr ⟨deltaOrdinal.transitive lambda₂ deltaAbove x inBound,inClass⟩
  · intro sample sample' value value' included type included' type' atValue atValue' z admitted
    exact (N.admittedPart_read (secondAt sample included type) functionI atValue admitted
      (admittedBound z admitted)).symm.trans
        (N.admittedPart_read (secondAt sample' included' type') functionI atValue' admitted
          (admittedBound z admitted))

end OpenTuring.SquareRepresentation.SquareContext
