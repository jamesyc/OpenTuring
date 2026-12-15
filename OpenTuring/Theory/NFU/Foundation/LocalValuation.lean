module
public import OpenTuring.Theory.NFU.Foundation.FixedArithmeticReading
public import OpenTuring.Theory.NFU.Foundation.Relational
public import OpenTuring.Arithmetic.Interpretation.NumeralPrinter
public import OpenTuring.Theory.NF.FiniteAxioms.LocalReading

/-! Actual source-language reading of a numeric atom in a supplied finite
valuation. Numerals use the fixed-world arithmetic printer; membership is
graph-type membership in that same fixed world. The code constructors and
their arithmetic graphs do not assert existence of a satisfying valuation. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.LocalValuation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Arithmetic.Interpretation
open NumeralPrinter

noncomputable def readCodeGraph : 𝚺ᴬ₁.Semisentence 4 :=
  .mkSigma “result marker valuation n.
    ∃ value bound member body,
      !(valueCodeGraph fixedNumeralInterpretation) value marker n ∧
      !qqBvarDef bound 0 ∧
      !(unDef (Target := language) (tq GraphSyntax.graphMembershipDef)) member bound valuation ∧
      !qqAndDef body value member ∧ !qqExsDef result body”

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def readCode (marker valuation n : V) : V :=
  ^∃ (valueCode fixedNumeralInterpretation marker n ^⋏
    un (Target := language) (tq GraphSyntax.graphMembershipDef) ^#0 valuation)

instance readCode_defined : 𝚺ᴬ₁-Function₃ (readCode : V → V → V → V) via readCodeGraph :=
  .mk fun values => by
    simp [readCodeGraph,readCode,(valueCode_defined fixedNumeralInterpretation).iff,
      (un_defined (Target := language) (tq GraphSyntax.graphMembershipDef)).iff]

instance readCode_definable : 𝚺ᴬ₁-Function₃ (readCode : V → V → V → V) :=
  readCode_defined.to_definable

theorem readCode_formed {marker valuation : V} (markerFormed : IsTerm language marker)
    (valuationFormed : IsTerm language valuation) (n : V) : IsFormula language (readCode marker valuation n) := by
  have numeric := valueCode_semiformula fixedNumeralInterpretation marker n markerFormed
  have membership : IsSemiformula language 1
      (un (Target := language) (tq GraphSyntax.graphMembershipDef) (^#0 : V) valuation) :=
    un_semiformula GraphSyntax.graphMembershipDef (by simp) (closed_semiterm valuationFormed 1)
  apply IsSemiformula.exs.mpr
  simpa only [zero_add] using (IsSemiformula.and.mpr ⟨numeric,membership⟩)

noncomputable def readFormula (marker valuation : Bootstrapping.Term V language) (n : V) :
    Bootstrapping.Formula V language :=
  ⟨readCode marker.val valuation.val n,readCode_formed marker.isSemiterm_zero valuation.isSemiterm_zero n⟩

/-- Free parameter zero is the valuation. Parameter one is the ignored
arithmetic marker, retained for compatibility with the generic printer. -/
noncomputable def numberRead (n : V) : V := readCode ^&1 ^&0 n

noncomputable def numberReadGraph : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “result n. ∃ marker valuation,
    !qqFvarDef marker 1 ∧ !qqFvarDef valuation 0 ∧ !readCodeGraph result marker valuation n”

instance numberRead_defined : 𝚺ᴬ₁-Function₁ (numberRead : V → V) via numberReadGraph :=
  .mk fun values => by simp [numberReadGraph,numberRead,readCode_defined.iff]

theorem numberRead_formed (n : V) : IsFormula language (numberRead n) :=
  readCode_formed (by simp) (by simp) n

noncomputable def atomAssignment :
    OpenTuring.FirstOrder.InternalPropositional.AtomAssignment
      NF.FiniteAxioms.language language V :=
  NF.FiniteAxioms.LocalReading.assignment numberRead numberReadGraph numberRead_defined numberRead_formed

theorem atomAssignment_shift : (atomAssignment (V := V)).ShiftInvariant :=
  NF.FiniteAxioms.LocalReading.assignment_shift numberRead numberReadGraph
    numberRead_defined numberRead_formed

end OpenTuring.Theory.NFU.Foundation.LocalValuation
