module

public import OpenTuring.Arithmetic.Interpretation.OrdinarySyntax
public import Foundation.FirstOrder.Arithmetic.Basic.Model

/-! Domain and graph-reading laws for a marker interpretation. -/

@[expose] public section

namespace OpenTuring.Arithmetic.Interpretation

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {Target : Language}

/-- The domain selected by the template at the specified marker. -/
abbrev DomainAt (ι : Interp Target) {W : Type*} [Tarski.Structure Target W] (e : W) :=
  { x : W // W ⊧/![e, x] ι.dom }

/-- An ambient candidate realizes a projected value only if it lies in the
interpreted domain. -/
def Represents {ι : Interp Target} {W A : Type*} [Tarski.Structure Target W] {e : W}
    (pr : DomainAt ι e → A) (candidate : W) (value : A) : Prop :=
  ∃ x : DomainAt ι e, x.val = candidate ∧ pr x = value

/-- A marker-specific reading of arithmetic. Graphs with valid inputs realize
their specified outputs and admit only witnesses in the domain. The marker
itself need not lie in the domain. -/
structure DomainReads (ι : Interp Target) {W A : Type*}
    [Tarski.Structure Target W] [ORingStructure A] (e : W)
    (pr : DomainAt ι e → A) : Prop where
  surj : Function.Surjective pr
  eq : ∀ (y : W) (x : DomainAt ι e), W ⊧/![e, y, x.val] ι.eq ↔ Represents pr y (pr x)
  lt : ∀ x y : DomainAt ι e, W ⊧/![e, x.val, y.val] ι.lt ↔ pr x < pr y
  zero : ∀ y, W ⊧/![e, y] ι.zero ↔ Represents pr y 0
  one : ∀ y, W ⊧/![e, y] ι.one ↔ Represents pr y 1
  add : ∀ (x y : DomainAt ι e) (out : W),
    W ⊧/![e, x.val, y.val, out] ι.add ↔ Represents pr out (pr x + pr y)
  mul : ∀ (x y : DomainAt ι e) (out : W),
    W ⊧/![e, x.val, y.val, out] ι.mul ↔ Represents pr out (pr x * pr y)

end OpenTuring.Arithmetic.Interpretation
