module
public import OpenTuring.Calculus.GuardedHull.Schemes
public import OpenTuring.Encoding.Pairing.Model

/-! Numerical Hilbert schemes with guarded membership vacuity and a
twice-quantified witness hull. The bundled presentation takes the
negation of an implication chain. A split presentation can supply
congruence, vacuity and the negated core separately. -/
@[expose] public section
namespace OpenTuring.Calculus.GuardedHull
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable section

def cI (a b : V) := 4 * cantor b a + 4
def cQ (x a : V) := cI a x + 1
def cM (a b : V) := cI a b + 1 + 1
def cE (a b : V) := cI a b + 1 + 1 + 1
def cAxA7 (a d h u : V) := Scheme.cAxA7 cI a d h u
def distribution (a d h : V) := Scheme.distribution cI cQ (1+1) a d h
def congruence (a d h : V) := Scheme.congruence cI cM cE a d h
def vacuity (a d h : V) := Scheme.vacuity cI cQ cM a d h
def cover (a d : V) := Scheme.cover cI cQ cM a d
def core (a d h : V) := Scheme.core cI cQ cM cE a d h
def gate (a d h : V) := Scheme.gate cI cQ cM cE (1+1) a d h
def bundled (a d h : V) := Scheme.bundled cI cQ cM cE (1+1) a d h

/-- The two side conditions allow d = h. The bound on u applies only
to the propositional scheme. Neither exchange nor equality witnesses
are included as extra axioms. -/
def AxiomAt (x : V) : Prop :=
  x = 0 ∨
  (∃ a d h u, u ≤ d ∧ x = cAxA7 a d h u) ∨
  (∃ a d h, x = distribution a d h) ∨
  (∃ a d h, a ≠ d ∧ a ≠ h ∧ x = bundled a d h)

end
end OpenTuring.Calculus.GuardedHull
