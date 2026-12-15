module
public import OpenTuring.Calculus.Applicative.Splitting

/-! Raw operations for interpreting the applicative language. These data require
neither first-order syntax nor a choice of model. -/
@[expose] public section
namespace OpenTuring.Calculus.Applicative.FirstOrder

structure Operations (A : Type u) extends Splitting.Signature A where
  base : A
  header : A → A

end OpenTuring.Calculus.Applicative.FirstOrder
