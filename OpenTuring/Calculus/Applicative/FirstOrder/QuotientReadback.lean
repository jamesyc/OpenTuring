module
public import OpenTuring.Calculus.Applicative.FirstOrder.Operations
public import OpenTuring.Calculus.Applicative.Readback
public import OpenTuring.Calculus.Applicative.SplittingQuotient

/-! Algebraic transport of readback through a split quotient. A representative
supplies one diagonal witness for all arguments. Neither header nor argument
is assumed to descend as a congruence operation. -/
@[expose] public section
namespace OpenTuring.Calculus.Applicative.FirstOrder
variable {A : Type u}

namespace Operations
variable (s : Operations A)
def initial (f w : A) : A := s.app f (s.app w s.base)
def read (f x : A) : A := s.app f (s.header x)
def project (f x : A) : A := s.app f (s.app (s.app x f) s.base)
def sample (f w : A) : A := s.read f (s.project f (s.read f (s.initial f w)))
end Operations

structure ReadbackLaws (s : Operations A) (R : A → A → Prop) : Prop where
  header : ∀ x y, R (s.app (s.header x) y) (Splitting.T s.toSignature y x)
  retrieval : ∀ x, R (s.app s.base (s.header x)) (s.constant x)
  diagonal : ∀ f x,
    R (s.app (Splitting.T s.toSignature (s.sample f (s.argument f f))
      (s.initial f (s.argument f f))) (s.app f x))
      (s.app (s.argument f f) (s.header x))

theorem ReadbackLaws.weaken {s : Operations A} {R S : A → A → Prop}
    (laws : ReadbackLaws s R) (contains : Splitting.Below R S) : ReadbackLaws s S where
  header x y := contains (laws.header x y)
  retrieval x := contains (laws.retrieval x)
  diagonal f x := contains (laws.diagonal f x)

namespace Quotient
variable {s : Operations A} {R : A → A → Prop}
variable (congruence : Splitting.Congruence s.toSignature R)
variable (laws : Splitting.PositiveLaws s.toSignature R)
variable (readback : ReadbackLaws s R)
include readback

theorem header_image (x : A) :
    congruence.inj (s.header x) =
      Splitting.header (congruence.model laws) (congruence.inj x) := by
  apply Splitting.extensional (congruence.pass laws)
  intro y
  refine Quotient.inductionOn y ?_
  intro y
  rw [Splitting.header_apply (congruence.model laws) (congruence.pass laws)]
  exact congruence.image (readback.header x y)

theorem base_retrieval (x : congruence.Space) :
    (congruence.model laws).app (congruence.inj s.base)
      (Splitting.header (congruence.model laws) x) =
        Splitting.K (congruence.model laws) x := by
  refine Quotient.inductionOn x ?_
  intro x
  change (congruence.model laws).app (congruence.inj s.base)
    (Splitting.header (congruence.model laws) (congruence.inj x)) = _
  rw [←header_image congruence laws readback]
  exact congruence.image (readback.retrieval x)

theorem read_image (f x : A) :
    congruence.inj (s.read f x) =
      Splitting.Readback.read (congruence.model laws) (congruence.inj f) (congruence.inj x) := by
  unfold Splitting.Readback.read
  rw [←header_image congruence laws readback]
  rfl

omit readback in
theorem project_image (f x : A) :
    congruence.inj (s.project f x) =
      Splitting.Readback.project (congruence.model laws) (congruence.inj s.base)
        (congruence.inj f) (congruence.inj x) := rfl

omit readback in
theorem initial_image (f w : A) :
    congruence.inj (s.initial f w) =
      Splitting.Readback.initial (congruence.model laws) (congruence.inj s.base)
        (congruence.inj f) (congruence.inj w) := rfl

theorem sample_image (f w : A) :
    congruence.inj (s.sample f w) =
      Splitting.Readback.sample (congruence.model laws) (congruence.inj s.base)
        (congruence.inj f) (congruence.inj w) := by
  change congruence.inj (s.read f (s.project f (s.read f (s.initial f w)))) = _
  rw [read_image congruence laws readback,project_image congruence laws,
    read_image congruence laws readback,initial_image congruence laws]
  rfl

theorem diagonal_equation (f : A) :
    Splitting.Readback.DiagonalEquation (congruence.model laws) (congruence.inj s.base)
      (congruence.inj f) (congruence.inj (s.argument f f)) := by
  intro x
  refine Quotient.inductionOn x ?_
  intro x
  have equation := congruence.image (readback.diagonal f x)
  change (congruence.model laws).app
    (Splitting.T (congruence.model laws) (congruence.inj (s.sample f (s.argument f f)))
      (congruence.inj (s.initial f (s.argument f f))))
    ((congruence.model laws).app (congruence.inj f) (congruence.inj x)) =
    (congruence.model laws).app (congruence.inj (s.argument f f))
      (congruence.inj (s.header x)) at equation
  rw [sample_image congruence laws readback,initial_image congruence laws,
    header_image congruence laws readback] at equation
  exact equation

theorem local_readback :
    Splitting.Readback.Local (congruence.model laws) (congruence.inj s.base) := by
  apply Splitting.Readback.local_of_diagonal (congruence.model laws) (congruence.pass laws)
  intro f
  refine ⟨congruence.inj (s.argument (congruence.rep f) (congruence.rep f)),?_⟩
  have equation := diagonal_equation congruence laws readback (congruence.rep f)
  rw [congruence.repEq] at equation
  exact equation

end Quotient
end OpenTuring.Calculus.Applicative.FirstOrder
