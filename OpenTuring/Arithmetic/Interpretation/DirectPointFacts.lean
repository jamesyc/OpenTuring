module
public import OpenTuring.Arithmetic.Interpretation.DirectReading

/-! Equality at represented points of a guarded arithmetic interpretation. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Interpretation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic OpenTuring.FirstOrder
variable {Host : Language} {P : DirectTemplates Host ℒₒᵣ} {W A : Type*}
variable [Tarski.Structure Host W] [ORingStructure A]
variable (reading : P.ModelReading W A)

theorem ofDirect_equality_points (marker : W) (a b : A) :
    (ofDirect P).eq.Evalb ![marker,reading.embed a,reading.embed b] ↔ a = b := by
  have normalized : (ofDirect P).eq.Evalb ![marker,reading.embed a,reading.embed b] ↔
      P.domain.val ![reading.embed a] ∧
      (P.rel .eq).val ![reading.embed a,reading.embed b] := by simp [ofDirect]
  have equality := reading.equalityOn (reading.embed a) (reading.embed b)
    (reading.domainAt a) (reading.domainAt b)
  exact normalized.trans ⟨fun valid => reading.embed.injective (equality.mp valid.2),
    fun same => ⟨reading.domainAt a,equality.mpr (congrArg reading.embed same)⟩⟩

theorem ofDirect_lessThan_points (marker : W) (a b : A) :
    (ofDirect P).lt.Evalb ![marker,reading.embed a,reading.embed b] ↔ a < b := by
  have result := reading.relation Language.ORing.Rel.lt ![a,b]
  change _ ↔ a < b at result
  simpa [ofDirect,Arithmetic.standardModel,Matrix.comp_vecCons',Matrix.constant_eq_singleton]
    using result

end OpenTuring.Arithmetic.Interpretation
