module
public import OpenTuring.RegisterMachine.Blocks.Semantics
public import OpenTuring.Arithmetic.FullDefinability

@[expose] public section
namespace OpenTuring.RegisterMachine.Blocks.Eight
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ArithmeticModel OpenTuring.Internal
variable {V : Type} [ORingStructure V]

theorem view₃ {f : V → V → V → Bank V} {a b c : Reg} (view : Triple f a b c)
    {n : Nat} {x y z : (Fin n → V) → V}
    (hx : Language.DefinableFunction ℒₒᵣ x)
    (hy : Language.DefinableFunction ℒₒᵣ y)
    (hz : Language.DefinableFunction ℒₒᵣ z) :
    ∀ r, Language.DefinableFunction ℒₒᵣ (fun u => (f (x u) (y u) (z u)).get r) := by
  intro r
  have eq (x y z : V) : f x y z = (((f 0 0 0).put a x).put b y).put c z := by
    rw [view.put1,view.put2,view.put3]
  have rep : f = fun x y z => (((f 0 0 0).put a x).put b y).put c z :=
    funext fun x => funext fun y => funext fun z => eq x y z
  rw [rep]
  simp only [Bank.put_get,OpenTuring.Store.set]
  by_cases hc : r = c
  · simp only [ite_eq_left hc]
    exact hz
  simp only [ite_eq_right hc]
  by_cases hb : r = b
  · simp only [ite_eq_left hb]
    exact hy
  simp only [ite_eq_right hb]
  by_cases ha : r = a
  · simp only [ite_eq_left ha]
    exact hx
  simp only [ite_eq_right ha]
  exact .const _

theorem view₂ {f : V → V → Bank V} {a b : Reg}
    (wa : ∀ x y z, (f x y).put a z = f z y)
    (wb : ∀ x y z, (f x y).put b z = f x z)
    {n : Nat} {x y : (Fin n → V) → V}
    (hx : Language.DefinableFunction ℒₒᵣ x) (hy : Language.DefinableFunction ℒₒᵣ y) :
    ∀ r, Language.DefinableFunction ℒₒᵣ (fun u => (f (x u) (y u)).get r) := by
  intro r
  have eq : f = fun x y => ((f 0 0).put a x).put b y := by
    funext x y; rw [wa,wb]
  rw [eq]
  simp only [Bank.put_get,OpenTuring.Store.set]
  by_cases hb : r = b
  · simp only [ite_eq_left hb]; exact hy
  simp only [ite_eq_right hb]
  by_cases ha : r = a
  · simp only [ite_eq_left ha]; exact hx
  simp only [ite_eq_right ha]
  exact .const _

scoped macro "defined_triple" v:ident : tactic => `(tactic| (
  rename_i df
  repeat' apply Language.Definable.all
  apply df <;> apply view₃ $v <;> definability))

scoped macro "defined_frame" : tactic => `(tactic| (
  simp only [Reg, Fin.forall_fin_succ, Fin.forall_fin_zero, Bank.get, roleAt,
    Bank.read, Fin.val_succ, Fin.val_zero, clean]
  repeat' apply And.intro
  all_goals definability))

end OpenTuring.RegisterMachine.Blocks.Eight
