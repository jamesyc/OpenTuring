module
public import OpenTuring.Calculus.Applicative.Splitting

/-! A represented header operation and the local readback consequence of a
diagonal equation. The diagonal witness is existential for each selector;
there is no claim that the raw witness operation respects a quotient.
-/
@[expose] public section

namespace OpenTuring.Calculus.Applicative.Splitting
variable {A : Type u} (s : Signature A)

/-- A represented map sending the constant function `K x` to its header. -/
def headerCode : A := s.app (S s) s.tester

def header (x : A) : A := s.app (headerCode s) (K s x)

theorem header_apply (laws : PositiveLaws s Eq) (x y : A) :
    s.app (header s x) y = T s y x := by
  have action := laws.b y s.tester (K s x)
  change s.app (header s x) y = s.app (s.app s.tester (K s y)) (s.app (K s x) y) at action
  rw [laws.k] at action
  exact action

namespace Readback

def initial (base f w : A) : A := s.app f (s.app w base)
def read (f x : A) : A := s.app f (header s x)
def project (base f x : A) : A := s.app f (s.app (s.app x f) base)
def sample (base f w : A) : A :=
  read s f (project s base f (read s f (initial s base f w)))

/-- The full diagonal equation before the successful-sample specialization. -/
def DiagonalEquation (base f w : A) : Prop :=
  ∀x, s.app (T s (sample s base f w) (initial s base f w)) (s.app f x) =
    s.app w (header s x)

/-- A successful sample reduces the diagonal tester to identity. -/
theorem of_equation (laws : PositiveLaws s Eq) {base f w : A}
    (equation : DiagonalEquation s base f w)
    (passed : sample s base f w = initial s base f w) :
    ∀x, s.app w (header s x) = s.app f x := by
  intro x
  have value := equation x
  rw [passed,laws.diag] at value
  exact value.symm

/-- The local law used by the Boolean Cantorian-set construction. -/
def Local (base : A) : Prop :=
  ∀f, ∃w, sample s base f w = initial s base f w →
    ∀x, s.app w (header s x) = s.app f x

theorem local_of_diagonal (laws : PositiveLaws s Eq) {base : A}
    (witness : ∀f, ∃w, DiagonalEquation s base f w) : Local s base := by
  intro f
  obtain ⟨w,equation⟩ := witness f
  exact ⟨w,of_equation s laws equation⟩

end Readback
end OpenTuring.Calculus.Applicative.Splitting
