module
import OpenTuring.Arithmetic.Interpretation.DomainSemantics

namespace InterpretationCheck

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.Arithmetic.Interpretation

/-- Positive naturals represent their predecessors. Zero is available in the
target as the marker and lies outside the interpreted domain. -/
def permissive : Interp ℒₒᵣ where
  mark := “e. e = 0”
  dom := “e x. 0 < x”
  eq := “e x y. x = y”
  lt := “e x y. x < y”
  zero := “e y. y = 1”
  one := “e y. y = 1+1”
  add := “e a b y. ⊤”
  mul := “e a b y. ∃ u v, a = u+1 ∧ b = v+1 ∧ y = (u*v)+1”

def project (x : DomainAt permissive (0 : Nat)) : Nat := x.val - 1

def point (n : Nat) : DomainAt permissive (0 : Nat) :=
  ⟨n + 1, by change 0 < n + 1; omega⟩

-- A valid pair of inputs cannot justify zero as the output of addition.
example : ¬ DomainReads permissive (0 : Nat) project := by
  intro reading
  obtain ⟨x, hx, _⟩ := (reading.add (point 0) (point 0) 0).mp (by simp [permissive])
  have positive := x.property
  change 0 < x.val at positive
  omega

end InterpretationCheck

set_option warningAsError true in
assert_not_imported Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Coding
  OpenTuring.Arithmetic.Interpretation.CodedRelational

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic OpenTuring.Arithmetic.Interpretation

variable {Target : Language} {ι : Interp Target} {W A : Type}
variable [Tarski.Structure Target W] [ORingStructure A]
variable {e : W} {pr : DomainAt ι e → A}

example (h : DomainReads ι e pr) (hi : Function.Injective pr) (x : DomainAt ι e) :
    h.faithfulEquiv hi x = pr x := rfl

example (h : DomainReads ι e pr) (s : Setoid (DomainAt ι e))
    (kernel : ∀ x y, s.r x y ↔ pr x = pr y) (x : DomainAt ι e) :
    h.quotientEquiv s kernel (Quotient.mk s x) = pr x := rfl

example (h : DomainReads ι e pr) (s : Setoid (DomainAt ι e))
    (kernel : ∀ x y, s.r x y ↔ pr x = pr y) (out : W) (x : DomainAt ι e) :
    W ⊧/![e, out, x.val] ι.eq ↔ ∃ w : DomainAt ι e, w.val = out ∧ s.r w x :=
  (h.eq out x).trans (DomainReads.quotient_represents s kernel out x)

example (h : DomainReads ι e pr) (x y : DomainAt ι e) (out : W)
    (outside : ¬ W ⊧/![e, out] ι.dom) : ¬ W ⊧/![e, x.val, y.val, out] ι.add := by
  intro graph
  obtain ⟨w, rfl, _⟩ := (h.add x y out).mp graph
  exact outside w.property

example (h : DomainReads ι e pr) (hi : Function.Injective pr) (x y : DomainAt ι e) :
    ∃! z : DomainAt ι e, W ⊧/![e, x.val, y.val, z.val] ι.add :=
  h.faithful_existsUnique hi (pr x + pr y) _ (h.add x y)
