module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.PreparedRigidity
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.PreparedNamedAlignment
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.WindowSatisfaction

/-! Actual bounded satisfaction from the two-stage preparation. The
construction supplies the evaluation window, common truth, finite mixed
supports and canonical-index agreement before invoking the literal
forty-clause checker. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Classes
open OpenTuring.Calculus.RelationEquations OpenTuring.SquareRepresentation
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open SupportedWindow
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => Subtype P
local notation "N" => arithmeticTranslation.Model (Subtype P)
attribute [local irreducible] arithmeticTranslation
variable {order : DefinableGlobalWellOrder (Subtype P)} (ladder : ClosedLadder order) (top : Ordinal (Subtype P))

theorem prepared_satisfaction {A : Type u} {M : Algebra A} (square : SquareContext M V)
    (readsMembership : ∀ x y : V, square.mem x y ↔ x ∈ y)
    (allOrdinals : ∀ x : V, IsOrdinal x → P x) (hasOmega : P (ω : V))
    {host admitted : A}
    (hostReading : ∀ point, square.square.rel host point point ↔ P point) (cutoff : N)
    (admissionReading : ∀ level entry : Point, square.square.rel admitted level.val entry.val ↔
      entry ∈ CanonicalAdmission.bound ladder cutoff.val level)
    (prepared : square.GoodPreparation host admitted (ω : V) (10*cutoff+15).val.val
      (firstPalette cutoff.val).val (top : Point).val
      (SupportedAlgebra.firstGraph ladder top (℘ (top : Point)) (10*cutoff+15).val cutoff.val (5*cutoff+6).val).val
      (SupportedAlgebra.secondGraph ladder top (℘ (top : Point)) (10*cutoff+15).val cutoff.val (5*cutoff+6).val).val) :
    ∃ truth : Point, FiniteSatisfaction.Satisfied truth cutoff.val := by
  obtain ⟨first,second,dividing,prepared⟩ := prepared
  obtain ⟨sample,full,enumeration,inSecond,below,proper,window,common,supported⟩ :=
    prepared_main_support ladder top square readsMembership allOrdinals hasOmega hostReading cutoff prepared
  have indices := prepared_named_indices_agree
    (ladder := ladder) (top := top) (square := square) (readsMembership := readsMembership)
    (allOrdinals := allOrdinals) (hasOmega := hasOmega) (hostReading := hostReading)
    (cutoff := cutoff) (admissionReading := admissionReading) (prepared := prepared)
    (enumeration := enumeration) (inSecond := inSecond)
  let truth := InternalAtoms.truthSet (SupportedAlgebra.algebra ladder top)
    (SupportedAlgebra.membership ladder top) (SupportedAlgebra.membership_defined ladder top)
    (mainPlacement full cutoff) cutoff.val (5*cutoff+6).val
  refine ⟨truth,window.satisfied ?_ supported indices⟩
  have starts : 5*cutoff+6 ≤ 2*(5*cutoff+6) := by
    simp only [two_mul]
    simp
  intro atom bounded center after before
  exact common bounded (starts.trans after) (by simpa only [position,Nat.cast_ofNat] using before)

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
