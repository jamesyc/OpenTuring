module
public import OpenTuring.Logic.Membership.ScopedFormula
public import OpenTuring.SetTheory.Arithmetic.Internal

/-! Scope-checked formulas for unordered and Kuratowski ordered pairs.
The syntax and its meaning require only a membership relation. -/
@[expose] public section
namespace OpenTuring.Logic.Membership.ScopedFormula

open OpenTuring.SetTheory.Arithmetic

def pair {n : Nat} (a b p : Fin n) : ScopedFormula n :=
  all (iff (memAt (0 : Fin _) p.succ)
    (either (eqAt (0 : Fin _) a.succ) (eqAt (0 : Fin _) b.succ)))

@[simp] theorem eval_formula_pair {V : Type u} {E : V → V → Prop} {s : Nat → V}
    (a b p : Fin n) : Membership.eval E (pair a b p).formula s ↔ Pair E (s a) (s b) (s p) := by
  simp [pair, Pair, pushValue]

def orderedPair {n : Nat} (a b p : Fin n) : ScopedFormula n :=
  ex (ex (both (pair a.succ.succ a.succ.succ (0 : Fin _).succ)
    (both (pair a.succ.succ b.succ.succ (0 : Fin _))
      (pair (0 : Fin _).succ (0 : Fin _) p.succ.succ))))

@[simp] theorem eval_formula_orderedPair {V : Type u} {E : V → V → Prop} {s : Nat → V}
    (a b p : Fin n) : Membership.eval E (orderedPair a b p).formula s ↔ OrderedPair E (s a) (s b) (s p) := by
  simp [orderedPair, OrderedPair, pushValue]

end OpenTuring.Logic.Membership.ScopedFormula
