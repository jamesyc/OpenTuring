module
public import OpenTuring.Theory.NF.PrimitiveRecursion
public import OpenTuring.Arithmetic.OperationLaws

/-! Addition and multiplication on internal natural classes. The operations
are obtained by homogeneous graph recursion; their graphs and six arithmetic
laws are derived, independently of a first-order arithmetic backend. -/
@[expose] public section

namespace OpenTuring.Theory.NF
variable {V : Type u} {E : V → V → Prop}

namespace NaturalSystem
variable (natural : NaturalSystem E) (model : SetModel E)

theorem identity_defined (model : SetModel E) : Definable E (fun _ : Fin 2 => 0) (fun args => args 0 = args 1) := by
  letI := model.nonempty
  exact Definable.eq 0 1 rfl

theorem successorStep_defined : Definable E (fun _ : Fin 3 => 0)
    (fun args => natural.succ (args 1) = args 2) := natural.succ_defined.unary 1 2 rfl

noncomputable def add (a b : V) : V :=
  natural.recurse model (base := id) (step := fun _ x => natural.succ x)
    (identity_defined model) natural.successorStep_defined a b

theorem add_defined : Definable E (fun _ : Fin 3 => 0)
    (fun args => natural.add model (args 0) (args 1) = args 2) :=
  natural.recurse_defined model (base := id) (step := fun _ x => natural.succ x)
    (identity_defined model) natural.successorStep_defined

theorem add_zero (a : V) : natural.add model a natural.zero = a :=
  natural.recurse_zero model (base := id) (step := fun _ x => natural.succ x)
    (identity_defined model) natural.successorStep_defined a

theorem add_succ (a : V) {b : V} (member : E b natural.domain) :
    natural.add model a (natural.succ b) = natural.succ (natural.add model a b) :=
  natural.recurse_succ model (base := id) (step := fun _ x => natural.succ x)
    (identity_defined model) natural.successorStep_defined a member

theorem add_mem {a b : V} (first : E a natural.domain) (second : E b natural.domain) :
    E (natural.add model a b) natural.domain :=
  natural.recurse_preserves model (P := fun x => E x natural.domain) (base := id) (step := fun _ x => natural.succ x)
    (identity_defined model) natural.successorStep_defined
    (Definable.mem_parameter 0 natural.domain) a first natural.succ_mem b second

theorem zeroBase_defined : Definable E (fun _ : Fin 2 => 0)
    (fun args => natural.zero = args 1) :=
  (Definable.eq_parameter (E := E) (types := fun _ : Fin 2 => 0) 1 natural.zero).congr
    (fun _ => eq_comm)

theorem additionStep_defined : Definable E (fun _ : Fin 3 => 0)
    (fun args => natural.add model (args 1) (args 0) = args 2) :=
  (natural.add_defined model).binary 1 0 2 rfl rfl

noncomputable def mul (a b : V) : V :=
  natural.recurse model (base := fun _ => natural.zero)
    (step := fun a x => natural.add model x a) natural.zeroBase_defined (natural.additionStep_defined model) a b

theorem mul_defined : Definable E (fun _ : Fin 3 => 0)
    (fun args => natural.mul model (args 0) (args 1) = args 2) :=
  natural.recurse_defined model (base := fun _ => natural.zero)
    (step := fun a x => natural.add model x a) natural.zeroBase_defined (natural.additionStep_defined model)

theorem mul_zero (a : V) : natural.mul model a natural.zero = natural.zero :=
  natural.recurse_zero model (base := fun _ => natural.zero)
    (step := fun a x => natural.add model x a) natural.zeroBase_defined (natural.additionStep_defined model) a

theorem mul_succ (a : V) {b : V} (member : E b natural.domain) :
    natural.mul model a (natural.succ b) = natural.add model (natural.mul model a b) a :=
  natural.recurse_succ model (base := fun _ => natural.zero)
    (step := fun a x => natural.add model x a) natural.zeroBase_defined (natural.additionStep_defined model) a member

theorem mul_mem {a b : V} (first : E a natural.domain) (second : E b natural.domain) :
    E (natural.mul model a b) natural.domain :=
  natural.recurse_preserves model (P := fun x => E x natural.domain) (base := fun _ => natural.zero)
    (step := fun a x => natural.add model x a) natural.zeroBase_defined (natural.additionStep_defined model)
    (Definable.mem_parameter 0 natural.domain) a natural.zero_mem
    (fun _ hx => natural.add_mem model hx first) b second

noncomputable def addElement (a b : natural.Carrier) : natural.Carrier :=
  ⟨natural.add model a.val b.val, natural.add_mem model a.property b.property⟩

noncomputable def mulElement (a b : natural.Carrier) : natural.Carrier :=
  ⟨natural.mul model a.val b.val, natural.mul_mem model a.property b.property⟩

/-- The six operation laws of PA on the actual internal natural subtype. -/
theorem operationLaws : OpenTuring.Arithmetic.OperationLaws natural.zeroElement natural.succElement
    (natural.addElement model) (natural.mulElement model) where
  succ_ne_zero n same := natural.succ_ne_zero n.val n.property (congrArg Subtype.val same)
  succ_inj := fun {a b} same => Subtype.ext
    (natural.succ_injective a.val b.val a.property b.property (congrArg Subtype.val same))
  add_zero a := Subtype.ext (natural.add_zero model a.val)
  add_succ a b := Subtype.ext (natural.add_succ model a.val b.property)
  mul_zero a := Subtype.ext (natural.mul_zero model a.val)
  mul_succ a b := Subtype.ext (natural.mul_succ model a.val b.property)

end NaturalSystem
end OpenTuring.Theory.NF
