module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedCanonicalIndices
import Mathlib.Tactic.Ring

/-! The actual second homogeneity identifies adjacent named members of
the supported algebra whenever the upper name belongs to its specified
admission bound. The name bound is kept explicit for the separate actual
support descent and canonical-domain propagation argument. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion OpenTuring.SetTheory.Order OpenTuring.SetTheory.Classes
open OpenTuring.Calculus.RelationEquations OpenTuring.SquareRepresentation
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => Subtype P
local notation "N" => arithmeticTranslation.Model (Subtype P)
attribute [local irreducible] arithmeticTranslation
variable {order : DefinableGlobalWellOrder (Subtype P)} (ladder : ClosedLadder order) (top : Ordinal (Subtype P))

theorem adjacent_named_indices_of_admission {A : Type u} {M : Algebra A} (square : SquareContext M V)
    (readsMembership : ∀ x y : V, square.mem x y ↔ x ∈ y)
    (cutoff base length term object : N) {admission : A} {dividing : Point} {homogeneous : V}
    {sample placement : Point}
    (admissionReading : ∀ entry : Point, square.square.rel admission dividing.val entry.val ↔
      entry ∈ CanonicalAdmission.bound ladder cutoff.val dividing)
    (constant : square.AdmittedHomogeneity admission (10*cutoff+15).val.val dividing.val
      (SupportedAlgebra.secondGraph ladder top (℘ (top : Point)) (10*cutoff+15).val cutoff.val
        (5*cutoff+6).val).val homogeneous)
    (enumeration : OrdinalSample.Enumerates length.val sample placement)
    (inHomogeneous : OpenTuring.SetTheory.Membership.Subset square.mem sample.val homogeneous)
    (bounded : sample ⊆ (top : Point))
    (space : 5*cutoff+6 ≤ base) (endpoint : (base+1)+(5*cutoff+6)+3 ≤ length)
    (termBound : term < cutoff) (objectBound : object < cutoff)
    (inside : evalAt ladder top placement base term 1 ∈ membersAt ladder top placement base object 1)
    (admittedIndex : CanonicalEnumeration.index order (membersAt ladder top placement base object 1)
      (evalAt ladder top placement base term 1) ∈ CanonicalAdmission.indexBound ladder dividing) :
    evalAt ladder top placement base term 0 ∈ membersAt ladder top placement base object 0 ∧
      CanonicalEnumeration.index order (membersAt ladder top placement base object 1)
        (evalAt ladder top placement base term 1) =
      CanonicalEnumeration.index order (membersAt ladder top placement base object 0)
        (evalAt ladder top placement base term 0) := by
  have leftSet : CanonicalIndices.memberSet (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.members ladder top)
      placement object.val (base+1).val = membersAt ladder top placement base object 1 := by
    simpa only [position,Nat.cast_one] using memberSet_eq_membersAt ladder top placement base object 1
  have rightSet : CanonicalIndices.memberSet (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.members ladder top)
      placement object.val base.val = membersAt ladder top placement base object 0 := by
    simpa only [position,Nat.cast_zero,add_zero] using memberSet_eq_membersAt ladder top placement base object 0
  have leftValue : InternalEvaluation.eval (SupportedAlgebra.algebra ladder top) placement term.val (base+1).val =
      evalAt ladder top placement base term 1 := by simp only [evalAt,position,Nat.cast_one,SupportedAlgebra.eval]
  have rightValue : InternalEvaluation.eval (SupportedAlgebra.algebra ladder top) placement term.val base.val =
      evalAt ladder top placement base term 0 := by simp only [evalAt,position,Nat.cast_zero,add_zero,SupportedAlgebra.eval]
  have rightEnd : base+(5*cutoff+6)+3 ≤ length :=
    (NaturalWindows.add_on_right (NaturalWindows.add_on_right (by simp : base ≤ base+1) (5*cutoff+6)) 3).trans endpoint
  have result := CanonicalIndices.named_indices_of_homogeneous_windows ladder top square readsMembership
    (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.members ladder top) (SupportedAlgebra.members_defined ladder top)
    cutoff length length (base+1) base term object admissionReading constant enumeration enumeration
    inHomogeneous inHomogeneous bounded bounded (space.trans (by simp)) space endpoint rightEnd termBound objectBound
    (by rwa [leftSet,leftValue]) (by rwa [leftSet,leftValue])
  simpa only [leftSet,rightSet,leftValue,rightValue] using result

theorem main_named_indices_of_admission {A : Type u} {M : Algebra A} (square : SquareContext M V)
    (readsMembership : ∀ x y : V, square.mem x y ↔ x ∈ y)
    (cutoff term object : N) {admission : A} {dividing : Point} {homogeneous : V}
    {sample placement : Point}
    (admissionReading : ∀ entry : Point, square.square.rel admission dividing.val entry.val ↔
      entry ∈ CanonicalAdmission.bound ladder cutoff.val dividing)
    (constant : square.AdmittedHomogeneity admission (10*cutoff+15).val.val dividing.val
      (SupportedAlgebra.secondGraph ladder top (℘ (top : Point)) (10*cutoff+15).val cutoff.val
        (5*cutoff+6).val).val homogeneous)
    (enumeration : OrdinalSample.Enumerates (3*(5*cutoff+6)+6).val sample placement)
    (inHomogeneous : OpenTuring.SetTheory.Membership.Subset square.mem sample.val homogeneous)
    (bounded : sample ⊆ (top : Point))
    (termBound : term < cutoff) (objectBound : object < cutoff)
    (inside : evalAt ladder top placement (2*(5*cutoff+6)) term 1 ∈
      membersAt ladder top placement (2*(5*cutoff+6)) object 1)
    (admittedIndex : CanonicalEnumeration.index order (membersAt ladder top placement (2*(5*cutoff+6)) object 1)
      (evalAt ladder top placement (2*(5*cutoff+6)) term 1) ∈ CanonicalAdmission.indexBound ladder dividing) :
    evalAt ladder top placement (2*(5*cutoff+6)) term 0 ∈ membersAt ladder top placement (2*(5*cutoff+6)) object 0 ∧
      CanonicalEnumeration.index order (membersAt ladder top placement (2*(5*cutoff+6)) object 1)
        (evalAt ladder top placement (2*(5*cutoff+6)) term 1) =
      CanonicalEnumeration.index order (membersAt ladder top placement (2*(5*cutoff+6)) object 0)
        (evalAt ladder top placement (2*(5*cutoff+6)) term 0) := by
  have endpoint : (2*(5*cutoff+6)+1)+(5*cutoff+6)+3 ≤ 3*(5*cutoff+6)+6 := by
    rw [show (2*(5*cutoff+6)+1)+(5*cutoff+6)+3 = 3*(5*cutoff+6)+4 by ring]
    exact (SampleBounds.affine_lt (5*cutoff+6) (by decide) (by decide)).le
  exact adjacent_named_indices_of_admission ladder top square readsMembership cutoff (2*(5*cutoff+6))
    (3*(5*cutoff+6)+6) term object admissionReading constant enumeration inHomogeneous bounded
    (by simp only [two_mul]; simp) endpoint termBound objectBound inside admittedIndex

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
