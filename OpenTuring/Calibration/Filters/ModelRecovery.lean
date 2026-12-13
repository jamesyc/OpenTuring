module
public import OpenTuring.Calibration.Filters.NamedRepresentatives
public import OpenTuring.SetTheory.Square.SquareAxioms
@[expose] public section

namespace OpenTuring.Calibration

open FFL FFL.FirstOrder
open OpenTuring.SquareRepresentation OpenTuring.SquareRepresentation.SetContextWithChoice

/-- Recover the named set model carried by the filtered relation algebra. -/
theorem named_model_of_filterTheory {A : Type} [Nonempty A]
    [Tarski.Structure FilterLanguage A] [Tarski.Structure.Eq FilterLanguage A]
    (model : A↓[FilterLanguage] ⊧* filterTheory) :
    ∃ (C : FilterModel A) (N : NamedModel (algebraOf A) C.Domain), N.mem = C.mem := by
  have laws := equations_of_filter_model model
  obtain ⟨F,meaning,hit⟩ := ultrafilter_of_filter_model model
  let C : FilterModel A := ⟨laws,F,meaning⟩
  have separating := C.relationLaws.separates_of_filter laws F hit
  obtain ⟨N,same⟩ := C.square.namedModel_of_separated laws separating
  refine ⟨C,N,?_⟩
  have membership : N.mem = C.mem := by
    funext x y
    change N.square.rel ((algebraOf A).constant .E) x y = _
    rw [same]
    rfl
  exact membership

end OpenTuring.Calibration
