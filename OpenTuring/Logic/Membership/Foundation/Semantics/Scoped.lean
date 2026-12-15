module
public import OpenTuring.Logic.Membership.Foundation.Scoped

/-! Evaluation of the scope-preserving Foundation-to-membership adapter at
an arbitrary finite assignment, extending the existing closed-sentence API. -/
@[expose] public section
namespace OpenTuring.Logic.Membership.Foundation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type u} [SetStructure V] [Nonempty V]

theorem fromFoundation_eval {n : Nat} (p : SetTheorySemisentence n) (env : Fin n → V) :
    (fromFoundation p).eval (fun x y : V => x ∈ y) env ↔ p.Evalb env := by
  obtain ⟨point⟩ := (inferInstance : Nonempty V)
  let total := ScopedFormula.extendEnv env point
  have agreement : (fun i : Fin n => total i.val) = env :=
    funext fun i => ScopedFormula.extendEnv_at env point i
  have source := (toSource_eval (Rewriting.emb p : Semiformula Language.set Nat n) total).symm
  have reading := (fromFoundation p).eval_extend (fun x y : V => x ∈ y) env point
  apply reading.trans
  change eval (fun x y : V => x ∈ y) (toSource (Rewriting.emb p : Semiformula Language.set Nat n)) total ↔ _
  exact source.trans (by rw [Semiformula.eval_emb,agreement])

end OpenTuring.Logic.Membership.Foundation
