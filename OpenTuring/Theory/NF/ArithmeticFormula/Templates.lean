module
public import OpenTuring.Theory.NF.ArithmeticFormula.Operations
public import OpenTuring.Theory.NF.PASemantics
public import OpenTuring.Logic.Membership.ArithmeticTranslation.Semantics
public import Mathlib.Data.Fin.VecNotation

/-! Instantiate the theory-independent arithmetic translator with the proved
finite-cardinal definitions. Only pure NF is used in this component. -/
@[expose] public section
namespace OpenTuring.Theory.NF.ArithmeticFormula
open OpenTuring.Logic.Membership UncheckedSetFormula ArithmeticTranslation
open OpenTuring.SetTheory.FiniteCardinal
open OpenTuring.ClassicalProof OpenTuring.ClassicalProof.Arithmetic
variable {V : Type u} {E : V → V → Prop}

/-- Parameter zero is the zero cardinal and parameter one is its natural domain. -/
def templates : Templates 2 where
  domain ps x := mem x (ps 1)
  zero ps x := eq (ps 0) x
  succ _ x y := classSuccessor x y
  add ps x y z := addition (ps 1) (ps 0) x y z
  mul ps x y z := multiplication (ps 1) (ps 0) x y z

theorem templates_scoped : templates.Scoped where
  domain := fun {_} _ hp {_} hx => scope_mem hx (hp 1)
  zero := fun {_} _ hp {_} hx => scope_eq (hp 0) hx
  succ := fun {_} _ _ {_ _} hx hy => scope_classSuccessor hx hy
  add := fun {_} _ hp {_ _ _} hx hy hz => scope_addition (hp 1) (hp 0) hx hy hz
  mul := fun {_} _ hp {_ _ _} hx hy hz => scope_multiplication (hp 1) (hp 0) hx hy hz

theorem templates_read (model : SetModel E) (data : Presentation E) :
    letI := (FiniteArithmetic.system model data).ambientPAStructure model
    Reads templates E ![data.zero,data.domain] (fun x => E x data.domain) := by
  let := (FiniteArithmetic.system model data).ambientPAStructure model
  constructor
  · intro d ps env default x hp hx values
    change holds E (mem x (ps 1)) d env default ↔ E (env x) data.domain
    rw [holds_mem E d x (ps 1) env default hx (hp 1),values 1]
    rfl
  · intro d ps env default x hp hx values
    change holds E (eq (ps 0) x) d env default ↔ data.zero = env x
    rw [holds_eq E d (ps 0) x env default (hp 0) hx,values 0]
    rfl
  · intro d ps env default x y _ hx hy _
    exact (holds_classSuccessor hx hy).trans (successor_iff model (env x) (env y))
  · intro d ps env default x y z hp hx hy hz values
    exact holds_addition model data (hp 1) (hp 0) hx hy hz (values 1) (values 0)
  · intro d ps env default x y z hp hx hy hz values
    exact holds_multiplication model data (hp 1) (hp 0) hx hy hz (values 1) (values 0)

theorem guarded_reading (natural : NaturalSystem E) (model : SetModel E)
    (p : PAFormula) (values : Nat → V) :
    @ArithmeticTranslation.Guarded V (natural.ambientPAStructure model)
      (fun x => E x natural.domain) p values ↔ natural.Guarded model p values := by
  induction p generalizing values with
  | bot | eq => rfl
  | and p q hp hq => exact and_congr (hp values) (hq values)
  | or p q hp hq => exact or_congr (hp values) (hq values)
  | imp p q hp hq => exact imp_congr (hp values) (hq values)
  | all x p ih => exact forall_congr' fun a => imp_congr Iff.rfl (ih (Function.update values x a))
  | ex x p ih => exact exists_congr fun a => and_congr Iff.rfl (ih (Function.update values x a))

end OpenTuring.Theory.NF.ArithmeticFormula
