module
public import Std

/-! Polynomial pairing and tagged binary trees. The definitions are generic
in the carrier operations. Discreteness and injectivity are proved separately
for arithmetic models. -/
@[expose] public section
namespace OpenTuring.Encoding.Pairing.Square
universe u
variable {A : Type u} [Add A] [Mul A]

def pair (left right : A) : A := (left + right) * (left + right) + left

def binary [One A] (tag left right : A) : A := pair tag (pair left right) + 1

end OpenTuring.Encoding.Pairing.Square
