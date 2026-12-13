module
public import OpenTuring.Calculus.CGB2.Proof.Quotation

/-! Discharge finite named-calculus premises in the internal compiler. -/

@[expose] public section

namespace OpenTuring.Calculus.CGB2.BeforeAX.Internal
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem swap_implication_prefix (premises : List A) (conclusion : A) :
    swA A hPA (premises.foldr (cIA A) conclusion) =
      (premises.map (swA A hPA)).foldr (cISwA A) (swA A hPA conclusion) := by
  induction premises with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldr_cons, pa_swA_cIA hPA, ih]
    rfl

theorem quote_implication_prefix (premises : List Nat) (conclusion : Nat) :
    ofNatA A (premises.foldr OpenTuring.ClassicalProof.Named.cI conclusion) =
      (premises.map (ofNatA A)).foldr (cIA A) (ofNatA A conclusion) := by
  induction premises with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldr_cons, ← OpenTuring.Calculus.CGB2.Proof.Quotation.imp hPA, ih]
    rfl

/-- A model-valued proof certificate can use a finite implication prefix
whose premises are already compiled under the same extra axioms. -/
theorem compiles_certificate_prefix {E : AxiomPrefix A}
    (reset : Reset E)
    (premises : List A) {conclusion : A}
    (admitted : ∀ p ∈ premises, Compiles E (swA A hPA p))
    (proof : CProofA A (premises.foldr (cIA A) conclusion)) :
    Compiles E (swA A hPA conclusion) := by
  have compiled := compiles_proof hPA reset proof
  rw [swap_implication_prefix hPA] at compiled
  apply compiles_discharge hPA reset _ (proof := compiled)
  rintro _ present
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp present
  exact admitted p hp

end OpenTuring.Calculus.CGB2.BeforeAX.Internal
