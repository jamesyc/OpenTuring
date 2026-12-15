module
public import OpenTuring.Theory.NF.Arithmetic
public import OpenTuring.Theory.NF.Naturals
public import OpenTuring.ClassicalProof.Arithmetic.Syntax

/-! The named first-order arithmetic structure on NF's internal natural
classes. The elementary operation laws are consequences of constructed
recursion; full formula induction is handled by the separate translation
module. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.ClassicalProof.Arithmetic

variable {V : Type u} {E : V → V → Prop}

namespace NaturalSystem
variable (natural : NaturalSystem E) (model : SetModel E)

@[instance_reducible] noncomputable def paStructure : PAStructure natural.Carrier where
  zero := natural.zeroElement
  succ := natural.succElement
  add := natural.addElement model
  mul := natural.mulElement model

theorem paArithmeticLaws : @ArithmeticLaws natural.Carrier (natural.paStructure model) :=
  natural.operationLaws model

end NaturalSystem
end OpenTuring.Theory.NF
