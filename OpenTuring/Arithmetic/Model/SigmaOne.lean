module
public import OpenTuring.Arithmetic.Model.FormulaBuilders

/-! A syntactic certificate for positive arithmetic formulas. No truth or PA
assumption enters this classification. The only universal quantifier is guarded
by a strict upper bound expressed before the quantified variable is introduced. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model
open _root_.FirstOrder _root_.FirstOrder.Language

/-- Positive Σ₁ grammar in the arithmetic language with the defined order
predicate `fLt`. This is a sufficient syntactic criterion, not a normalizer. -/
inductive IsSigmaOne : {n : ℕ} → L_arith.BoundedFormula Empty n → Prop where
  | eq {n} (x y : L_arith.Term (Empty ⊕ Fin n)) : IsSigmaOne (eqFA x y)
  | bot {n} : IsSigmaOne (⊥ : L_arith.BoundedFormula Empty n)
  | conj {n} {p q : L_arith.BoundedFormula Empty n} :
      IsSigmaOne p → IsSigmaOne q → IsSigmaOne (p ⊓ q)
  | disj {n} {p q : L_arith.BoundedFormula Empty n} :
      IsSigmaOne p → IsSigmaOne q → IsSigmaOne (p ⊔ q)
  | existsVar {n} {p : L_arith.BoundedFormula Empty (n+1)} :
      IsSigmaOne p → IsSigmaOne (BoundedFormula.ex p)
  | boundedAll {n} (bound : L_arith.Term (Empty ⊕ Fin n))
      {body : L_arith.BoundedFormula Empty (n+1)} : IsSigmaOne body →
      IsSigmaOne (BoundedFormula.all
        (fLt (bvarA (Fin.last n)) (liftT (Nat.le_succ n) bound) ⟹ body))

namespace IsSigmaOne

variable {n : ℕ} (a b i y : L_arith.Term (Empty ⊕ Fin n))

theorem pair : IsSigmaOne (fCPair a b y) :=
  .existsVar (.existsVar (.conj (.conj (.eq ..) (.eq ..)) (.eq ..)))

theorem beta : IsSigmaOne (fBeta a b i y) :=
  .existsVar (.existsVar (.conj (.eq ..) (.eq ..)))

theorem disjunction (ps : List (L_arith.BoundedFormula Empty n))
    (h : ∀ p ∈ ps, IsSigmaOne p) : IsSigmaOne (fDisj ps) := by
  induction ps with
  | nil => exact .bot
  | cons p ps ih =>
    exact .disj (h _ List.mem_cons_self) (ih fun q hq => h _ (List.mem_cons_of_mem _ hq))

end IsSigmaOne
end OpenTuring.Arithmetic.Model
