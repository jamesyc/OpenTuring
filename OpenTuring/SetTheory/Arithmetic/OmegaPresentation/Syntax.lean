module
public import OpenTuring.Logic.SetScope
public import OpenTuring.Arithmetic.Model.Language

/-! Translate arithmetic syntax to scoped membership formulas. Interpretation
in an actual model of arithmetic is a separate step. -/
@[expose] public section
namespace OpenTuring.SetTheory.Arithmetic.OmegaPresentation
open OpenTuring.Logic.Membership OpenTuring.Arithmetic.Model
open ScopedFormula

def level {n : Nat} (i : Fin n) := n - (i.val + 1)
theorem lt_depth {n : Nat} (i : Fin n) : level i < n := by unfold level; omega

def emptyF {n : Nat} (a : Fin n) : ScopedFormula n :=
  ⟨UncheckedSetFormula.empty (level a) n,
    UncheckedSetFormula.scope_empty (lt_depth a)⟩

def succF {n : Nat} (a b : Fin n) : ScopedFormula n :=
  ⟨UncheckedSetFormula.successor (level a) (level b) n,
    UncheckedSetFormula.scope_successor (lt_depth a) (lt_depth b)⟩

def natF {n : Nat} (a : Fin n) : ScopedFormula n :=
  ⟨UncheckedSetFormula.natObject (level a) n,
    UncheckedSetFormula.scope_natObject (lt_depth a)⟩

def addF {n : Nat} (a b c : Fin n) : ScopedFormula n :=
  ⟨UncheckedSetFormula.addition (level a) (level b) (level c) n,
    UncheckedSetFormula.scope_addition (lt_depth a) (lt_depth b) (lt_depth c)⟩

def mulF {n : Nat} (a b c : Fin n) : ScopedFormula n :=
  ⟨UncheckedSetFormula.multiplication (level a) (level b) (level c) n,
    UncheckedSetFormula.scope_multiplication (lt_depth a) (lt_depth b) (lt_depth c)⟩

def termGraph {α : Type} : {n : Nat} → (α → Fin n) → Fin n → L_arith.Term α → ScopedFormula n
  | _, ρ, y, .var x => eqAt y (ρ x)
  | _, _, y, .func .zero _ => emptyF y
  | _, ρ, y, .func .succ ts => ex (both (termGraph (fun i => (ρ i).succ) 0 (ts 0)) (succF 0 y.succ))
  | _, ρ, y, .func .add ts => ex (ex (both (termGraph (fun i => (ρ i).succ.succ) 1 (ts 0))
      (both (termGraph (fun i => (ρ i).succ.succ) 0 (ts 1)) (addF 1 0 y.succ.succ))))
  | _, ρ, y, .func .mul ts => ex (ex (both (termGraph (fun i => (ρ i).succ.succ) 1 (ts 0))
      (both (termGraph (fun i => (ρ i).succ.succ) 0 (ts 1)) (mulF 1 0 y.succ.succ))))

def formulaGraph : {k n : Nat} → (Fin k → Fin n) → L_arith.BoundedFormula _root_.Empty k → ScopedFormula n
  | _, _, _, .falsum => falsity
  | _, _, _, .rel r _ => _root_.Empty.elim r
  | _, _, ρ, .equal t u => ex (both (termGraph (Sum.elim _root_.Empty.elim (fun i => (ρ i).succ)) 0 t)
      (termGraph (Sum.elim _root_.Empty.elim (fun i => (ρ i).succ)) 0 u))
  | _, _, ρ, .imp p q => implies (formulaGraph ρ p) (formulaGraph ρ q)
  | _, _, ρ, .all p => all (implies (natF 0) (formulaGraph (Fin.snoc (fun i => (ρ i).succ) 0) p))

end OpenTuring.SetTheory.Arithmetic.OmegaPresentation
