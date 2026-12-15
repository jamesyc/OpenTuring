module

public import OpenTuring.Theory.NFU.Operations
public import OpenTuring.Logic.StratifiedDefinitions.FunctionSubstitution

/-! Finite iteration of the singleton operation on objects, with exact type
increments and injectivity. This component does not assume CS or Infinity. -/
@[expose] public section
namespace OpenTuring.Theory.NFU
open NF (Definable)
namespace SetModel
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

noncomputable def raiseObject : Nat → V → V
  | 0, a => a
  | n + 1, a => model.singleton (raiseObject n a)

omit [Nonempty V] in
theorem raiseObject_injective (n : Nat) {a b : V}
    (same : model.raiseObject n a = model.raiseObject n b) : a = b := by
  induction n with
  | zero => exact same
  | succ n ih => exact ih (model.singleton_injective same)

theorem raiseObject_defined (amount : Nat) {n : Nat} {types : Fin n → Int}
    (x result : Fin n) (level : types result = types x + amount) :
    Definable E types (fun args => model.raiseObject amount (args x) = args result) := by
  induction amount generalizing n with
  | zero => exact Definable.eq x result (by simpa using level.symm)
  | succ amount ih =>
      let inner : Fin (n+1) → Int := Fin.cases (types x + amount) types
      have input : Definable E inner
          (fun args => model.raiseObject amount (args x.succ) = args 0) :=
        ih x.succ 0 rfl
      have output : Definable E inner
          (fun args => model.singleton (args 0) = args result.succ) :=
        model.singleton_defined 0 result.succ (by
          change types result = (types x + (amount : Int)) + 1
          omega)
      exact input.substitute
        (f := fun args => model.raiseObject amount (args x))
        (P := fun value args => model.singleton value = args result) output

end SetModel
end OpenTuring.Theory.NFU
