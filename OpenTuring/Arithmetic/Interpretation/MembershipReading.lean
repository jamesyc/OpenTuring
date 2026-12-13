module
public import OpenTuring.Arithmetic.Interpretation.DomainSemantics
public import OpenTuring.Logic.Membership.ArithmeticSoundness
public import Foundation.FirstOrder.SetTheory.Basic.Misc

/-! Use a chosen definable-domain or quotient interpretation as an arithmetic
reading for the membership calculus. The projection laws are the existing
`DomainReads` contract; no second interpretation contract is introduced. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Interpretation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory

/-- One assignment includes the selected marker, its domain interpretation, and
values of the free arithmetic variables in that domain. -/
structure DomainReadingAssignment (ι : Interp ℒₛₑₜ) (A : Type a) [ORingStructure A]
    (V : Type u) [SetStructure V] where
  marker : V
  project : DomainAt ι marker → A
  reads : DomainReads ι marker project
  values : Nat → DomainAt ι marker

/-- Read arithmetic in the caller's carrier through the supplied domain projection.
The carrier may be a quotient or a nonstandard arithmetic structure. -/
def membershipReading (ι : Interp ℒₛₑₜ) (A : Type a) [ORingStructure A] :
    OpenTuring.Logic.Membership.ArithmeticReading (Proposition ℒₒᵣ) where
  closed p := p.freeVariables = ∅
  standard p env := p.Eval ![] env
  Assignment V E := letI : SetStructure V := ⟨fun y x => E x y⟩; DomainReadingAssignment ι A V
  internal := fun p {V} {E} assignment =>
    letI : SetStructure V := ⟨fun y x => E x y⟩
    p.Eval ![] (assignment.project ∘ assignment.values)

/-- The membership reading reuses the general domain translation theorem, including
surjective quotient projections and guards on all quantified witnesses. -/
theorem DomainReadingAssignment.translation_eval {ι : Interp ℒₛₑₜ} {A : Type a}
    [ORingStructure A] {V : Type u} [SetStructure V]
    (assignment : DomainReadingAssignment ι A V) (p : Proposition ℒₒᵣ)
    (markerTerm : Semiterm ℒₛₑₜ Nat 0)
    (marker : markerTerm.val ![] (Subtype.val ∘ assignment.values) = assignment.marker) :
    (Jx ι markerTerm p).Eval ![] (Subtype.val ∘ assignment.values) ↔
      (membershipReading ι A).internal (E := fun x y : V => x ∈ y) p assignment := by
  simpa [membershipReading, Matrix.empty_eq] using
    eval_Jx_onDomain assignment.reads p markerTerm (Fin.elim0) assignment.values
      (by simpa [Matrix.empty_eq] using marker)

end OpenTuring.Arithmetic.Interpretation
