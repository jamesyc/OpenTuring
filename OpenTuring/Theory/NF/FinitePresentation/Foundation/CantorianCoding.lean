module
public import OpenTuring.Theory.NF.FinitePresentation.Foundation.Coding
public import OpenTuring.Theory.NF.FinitePresentation.Foundation.Cantorian

/-! The optional CS extension uses the same literal finite-list recognizer. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FinitePresentation.Foundation
open FFL FFL.FirstOrder

noncomputable instance : withCStheory.Δ₁ := Theory.Δ₁.ofList sentencesWithCS

end OpenTuring.Theory.NF.FinitePresentation.Foundation
