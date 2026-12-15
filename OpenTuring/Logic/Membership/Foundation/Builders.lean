module
public import OpenTuring.Logic.Membership.Foundation.Scoped
public import OpenTuring.Logic.SetScope

/-! Convert a scope-checked membership builder to a Foundation semisentence.
Builder parameters use levels; Foundation parameters use indices. Reversing
the parameter substitution once preserves the builder's displayed order. -/
@[expose] public section
namespace OpenTuring.Logic.Membership.Foundation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open UncheckedSetFormula

def ofBuilder {n : Nat} (p : UncheckedSetFormula) (scope : Scoped n p) :
    SetTheorySemisentence n :=
  Rew.subst (fun i => .bvar i.rev) ▹ (toFoundation ⟨p n,scope⟩)

theorem ofBuilder_eval {V : Type u} [SetStructure V] [Nonempty V]
    {n : Nat} (p : UncheckedSetFormula) (scope : Scoped n p)
    (env : Fin n → V) (default : V) :
    (ofBuilder p scope).Eval env Empty.elim ↔
      holds (fun x y : V => x ∈ y) p n (ScopedFormula.extendEnv env default) default := by
  simpa only [ofBuilder,Semiformula.eval_substs,Function.comp_def,Semiterm.val_bvar] using
    (toFoundation_eval (⟨p n,scope⟩ : ScopedFormula n) (fun i => env i.rev)).trans
      (eval_scoped p scope env default)

end OpenTuring.Logic.Membership.Foundation
