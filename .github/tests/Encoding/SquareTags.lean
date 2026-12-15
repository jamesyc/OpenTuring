module
import OpenTuring.Encoding.Pairing.Square.Tags

/-! Both tag families are available without any predicate convention. -/
set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.Encoding.Pairing.Square.Tags
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

-- The polynomial graph certificates do not need induction.
example {B : Type u} [ORingStructure B] : 𝚺ᴬ₀-Function₂ (evenCode : B → B → B) :=
  evenCode_defined

example {B : Type u} [ORingStructure B] : 𝚺ᴬ₀-Function₂ (oddCode : B → B → B) :=
  oddCode_defined

variable {A : Type u} [ORingStructure A] [A↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

example (x y z w : A) : evenCode x y ≠ oddCode z w :=
  evenCode_ne_oddCode x y z w

example (x y z w : A) : oddCode x y = oddCode z w ↔ x = z ∧ y = w :=
  oddCode_inj

example (x y : A) : x ≤ evenCode x y ∧ y ≤ evenCode x y :=
  evenCode_coordinates x y
