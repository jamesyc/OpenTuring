module
public import OpenTuring.Logic.Membership.ScopedFormula
public import OpenTuring.Logic.Membership.Foundation.Syntax.Bounds
public import OpenTuring.Logic.Membership.Foundation.Semantics.FromSource
public import OpenTuring.Logic.Membership.Foundation.Semantics.ToSource

/-! Scope-preserving adapters between the two membership-syntax backends.
The existing raw translations remain the implementation; these adapters retain
the finite scope in their input and output types. -/
@[expose] public section
namespace OpenTuring.Logic.Membership.Foundation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

theorem ofSource_freeVariables {n : Nat} (p : OpenTuring.Logic.Membership.Formula)
    (bound : Bound p n) : (ofSource n p).freeVariables = ∅ := by
  induction p generalizing n with
  | bot => rfl
  | mem i j =>
    simp [ofSource, Semiformula.freeVariables_rel, Finset.biUnion_eq_empty,
      Fin.forall_fin_two, sourceTerm, bound.1, bound.2]
  | eq i j =>
    simp [ofSource, Semiformula.freeVariables_rel, Finset.biUnion_eq_empty,
      Fin.forall_fin_two, sourceTerm, bound.1, bound.2]
  | and p q hp hq =>
    change (ofSource n p).freeVariables ∪ (ofSource n q).freeVariables = ∅
    simp [hp bound.1, hq bound.2]
  | or p q hp hq =>
    change (ofSource n p).freeVariables ∪ (ofSource n q).freeVariables = ∅
    simp [hp bound.1, hq bound.2]
  | imp p q hp hq =>
    change ((ofSource n p) 🡒 (ofSource n q)).freeVariables = ∅
    simp [hp bound.1, hq bound.2]
  | all p ih => exact ih bound
  | ex p ih => exact ih bound

/-- Convert a scoped membership formula to Foundation syntax with no free symbols. -/
def toFoundation {n : Nat} (p : ScopedFormula n) : SetTheorySemisentence n :=
  (ofSource n p.formula).toEmpty (ofSource_freeVariables p.formula p.bound)

/-- Convert a Foundation semisentence while retaining its binder scope. -/
def fromFoundation {n : Nat} (p : SetTheorySemisentence n) : ScopedFormula n :=
  ⟨toSource (Rewriting.emb p : Semiformula Language.set Nat n), by
    have h := toSource_bound (n := n) (m := 0)
      (Rewriting.emb p : Semiformula Language.set Nat n) (by
        intro j occurs
        simp only [Semiformula.FVar?, Semiformula.freeVariables_emb, Finset.notMem_empty] at occurs)
    simpa using h⟩

/-- This comparison uses a total assignment only in the raw backend; the scoped
formula itself has the finite-assignment semantics. -/
theorem toFoundation_eval {V : Type u} [SetStructure V] [Nonempty V]
    {n : Nat} (p : ScopedFormula n) (env : Fin n → V) :
    (toFoundation p).Eval env Empty.elim ↔ p.eval (fun x y : V => x ∈ y) env := by
  obtain ⟨point⟩ := (inferInstance : Nonempty V)
  let free : Nat → V := fun _ => point
  have stripped := Semiformula.eval_emb (s := standardStructure V) (b := env) (f := free)
    (toFoundation p)
  rw [show (Rewriting.emb (toFoundation p) : Semiformula Language.set Nat n) = ofSource n p.formula from
    Semiformula.emb_toEmpty _ _] at stripped
  have finite := p.eval_iff_eval (fun x y : V => x ∈ y) env
    (certificateAssignment n env free) (fun i => by simp [certificateAssignment, i.isLt])
  exact stripped.symm.trans ((certificate_ofSource_eval p.formula n env free).trans finite.symm)

theorem toFoundation_models {V : Type u} [SetStructure V] [Nonempty V]
    (p : OpenTuring.Logic.Membership.Sentence) (env : Nat → V) :
    V↓[ℒₛₑₜ] ⊧ toFoundation p ↔ eval (fun x y : V => x ∈ y) p.formula env := by
  have finite := (toFoundation_eval p Fin.elim0).trans
    (p.eval_iff_eval (fun x y : V => x ∈ y) Fin.elim0 env (fun i => Fin.elim0 i))
  simpa [models_iff, Semiformula.Realize, Matrix.empty_eq] using finite

theorem fromFoundation_models {V : Type u} [SetStructure V] [Nonempty V]
    (p : SetTheorySentence) (env : Nat → V) :
    eval (fun x y : V => x ∈ y) (fromFoundation p).formula env ↔ V↓[ℒₛₑₜ] ⊧ p := by
  simpa [fromFoundation, models_iff, Semiformula.Realize, Matrix.empty_eq] using
    (toSource_eval (Rewriting.emb p : SetTheoryProposition) env).symm

end OpenTuring.Logic.Membership.Foundation
