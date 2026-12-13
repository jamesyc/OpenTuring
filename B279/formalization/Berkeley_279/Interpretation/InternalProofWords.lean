module
public import Berkeley_279.Interpretation.NamedTheory
public import Berkeley_279.Source.ArithmeticQuotation
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Quotation
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Completeness
@[expose] public section

namespace Berkeley_279.Interpretation
open FirstOrder FirstOrder.Language OpenTuring.Arithmetic.Model
open OpenTuring.Calculus.CGB2.BeforeAX.Internal
open OpenTuring.ClassicalProof.Named
variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

/-- The exact emitter quotations interpret every standard derivation in the
native four-axiom calculus as a proof-word compiler inside an arbitrary PA model. -/
theorem native_compiles {p : Nat} (proof : OpenTuring.Calculus.CGB2.BeforeAX.Derives Source.extraAxioms p) :
    Compiles (Source.extraAxiomsA (A := A)) (ofNatA A p) := by
  apply compiles_native_quote hPA (Source.resetA hPA) Source.extraAxioms
    (proof := proof)
  intro p member
  rw [Source.extraAxiomsA_quote hPA]
  exact List.mem_map.mpr ⟨p, member, rfl⟩

theorem named_native_compiles {p : Nat} (proof : NamedTheory.Native p) :
    Compiles (Source.extraAxiomsA (A := A)) (swA A hPA (ofNatA A p)) := by
  rw [swap_quote hPA]
  exact native_compiles hPA proof

/-- In particular, the four closed matrices and the explicit equality
definition used in the ordinary model construction have actual internal
extension proofs, obtained from their already proved native derivations. -/
theorem named_axiom_compiles (p : FOFormula) (hAx : NamedTheory.Axiom p) :
    Compiles (Source.extraAxiomsA (A := A)) (swA A hPA (ofNatA A (toCGB2 p))) :=
  named_native_compiles hPA (NamedTheory.axiom_native p hAx)

theorem internal_contradiction_halts
    (proof : Compiles (Source.extraAxiomsA (A := A)) (ofNatA A 1)) :
    Halts (Source.extraAxiomsA (A := A)) :=
  halts_of_compiles hPA (Source.resetA hPA) proof

end Berkeley_279.Interpretation
