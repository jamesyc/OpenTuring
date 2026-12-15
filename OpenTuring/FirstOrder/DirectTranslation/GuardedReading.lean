module
public import OpenTuring.FirstOrder.DirectTranslation.Composition

/-! Guarded output values for a direct interpretation. The candidate output
may be any ambient object; the domain guard supplies its unique guest point. -/
@[expose] public section
namespace OpenTuring.FirstOrder.DirectTemplates.ModelReading
open FFL FFL.FirstOrder
variable {H G : Language} {P : DirectTemplates H G} {M N : Type*}
variable [Tarski.Structure H M] [Tarski.Structure G N]
variable (reading : ModelReading P M N)

theorem guarded_function {k : Nat} (symbol : G.Func k) (arguments : Fin k → N)
    (output : M) :
    P.domain.val ![output] ∧
        (P.func symbol).val (output :> reading.embed ∘ arguments) ↔
      output = reading.embed (Tarski.Structure.func symbol arguments) := by
  constructor
  · rintro ⟨inside,graph⟩
    obtain ⟨value,rfl⟩ := (reading.domain output).mp inside
    exact congrArg reading.embed ((reading.function symbol arguments value).mp graph)
  · rintro rfl
    exact ⟨reading.domainAt _,(reading.function symbol arguments _).mpr rfl⟩

end OpenTuring.FirstOrder.DirectTemplates.ModelReading
