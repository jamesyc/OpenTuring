module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedAlgebra
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.FirstSampleColors
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.CanonicalSampleTables

/-! Both concrete sample colorings for the actual supported-tower
algebra. The first palette depends only on the represented cutoff; the
second table uses the actual member sets of evaluated objects. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedAlgebra
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

noncomputable def members (lower _upper object : V) : V :=
  objectExtension (pool ladder top) (books ladder top) (decoders ladder top) object lower

theorem members_defined : ℒₛₑₜ-function₃[V] (members ladder top) :=
  Language.DefinableFunction₂.comp
    (hF := objectExtension_uniform_defined (pool ladder top) (books ladder top) (decoders ladder top))
    (Language.DefinableFunction.projection 2) (Language.DefinableFunction.projection 0)

theorem membership_members (lower upper first second : V) :
    membership ladder top lower upper first second ↔ first ∈ members ladder top lower upper second := Iff.rfl

noncomputable def firstGraph (samples length cutoff center : V) : V :=
  MarkerColors.firstSampleColorGraph ladder top (algebra ladder top)
    (membership ladder top) (membership_defined ladder top) samples length cutoff center

theorem firstGraph_function (samples length cutoff center : V) :
    firstGraph ladder top samples length cutoff center ∈ MarkerColors.firstPalette cutoff ^ samples :=
  MarkerColors.firstSampleColorGraph_function ladder top (algebra ladder top)
    (membership ladder top) (membership_defined ladder top) samples length cutoff center

noncomputable def secondGraph (samples length cutoff center : V) : V :=
  CanonicalIndices.sampleTableGraph order (algebra ladder top)
    (members ladder top) (members_defined ladder top) samples length cutoff center

theorem secondGraph_isFunction (samples length cutoff center : V) :
    IsFunction (secondGraph ladder top samples length cutoff center) :=
  CanonicalIndices.sampleTableGraph_isFunction order (algebra ladder top)
    (members ladder top) (members_defined ladder top) samples length cutoff center

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedAlgebra
