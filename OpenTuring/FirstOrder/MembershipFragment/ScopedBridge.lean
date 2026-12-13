module
public import OpenTuring.FirstOrder.MembershipFragment
public import OpenTuring.Logic.Membership.ScopedFormula

/-! Translate the scope-checked membership syntax into the finite fragment and
Foundation syntax, preserving finite-assignment truth even on empty carriers. -/
@[expose] public section

namespace OpenTuring.FirstOrder.MembershipFragment

namespace ScopedBridge

open OpenTuring.Logic.Membership (Bound ScopedFormula)

/-- Eliminate redundant propositional constructors without changing variable slots. -/
def lower : (p : OpenTuring.Logic.Membership.Formula) → {n : Nat} → Bound p n → Formula n
  | .bot, _, _ => .bot
  | .mem i j, _, bound => .mem ⟨i, bound.1⟩ ⟨j, bound.2⟩
  | .eq i j, _, bound => .eq ⟨i, bound.1⟩ ⟨j, bound.2⟩
  | .and p q, _, bound => (lower p bound.1).conjunction (lower q bound.2)
  | .or p q, _, bound => .imp (lower p bound.1).negation (lower q bound.2)
  | .imp p q, _, bound => .imp (lower p bound.1) (lower q bound.2)
  | .all p, _, bound => (lower p bound).universal
  | .ex p, _, bound => .ex (lower p bound)

theorem lower_eval {V : Type u} (E : V → V → Prop)
    (p : OpenTuring.Logic.Membership.Formula) {n : Nat} (bound : Bound p n) (env : Fin n → V) :
    (lower p bound).eval E env ↔ p.evalScoped E bound env := by
  classical
  induction p generalizing n with
  | bot | mem | eq => rfl
  | and p q hp hq =>
    exact (Formula.eval_conjunction E _ _ env).trans
      (and_congr (hp bound.1 env) (hq bound.2 env))
  | or p q hp hq =>
    simp only [lower, Formula.eval, Formula.eval_negation, hp bound.1 env, hq bound.2 env,
      OpenTuring.Logic.Membership.Formula.evalScoped, imp_iff_not_or, not_not]
  | imp p q hp hq => exact imp_congr (hp bound.1 env) (hq bound.2 env)
  | all p hp =>
    exact (Formula.eval_universal E _ env).trans (forall_congr' fun x => hp bound (Fin.cases x env))
  | ex p hp => exact exists_congr fun x => hp bound (Fin.cases x env)

/-- The corresponding Foundation sentence with the same finite free-variable context. -/
def toFoundation (p : ScopedFormula n) : FFL.FirstOrder.SetTheorySemisentence n :=
  toFormula (lower p.formula p.bound)

theorem toFoundation_eval {V : Type u} [FFL.SetStructure V]
    (p : ScopedFormula n) (env : Fin n → V) :
    (toFoundation p).Evalb env ↔ p.eval (fun x y : V => x ∈ y) env :=
  (toFormula_eval (lower p.formula p.bound) env).trans (lower_eval _ p.formula p.bound env)

end ScopedBridge
end OpenTuring.FirstOrder.MembershipFragment
