module
public import OpenTuring.FirstOrder.MembershipFragment

/-! Truth is invariant under isomorphisms of membership relations. -/
public section
namespace OpenTuring.FirstOrder.MembershipFragment
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {D : Type*}

theorem Formula.eval_equiv {D' : Type*} (q : D ≃ D') (E : D → D → Prop) (E' : D' → D' → Prop)
    (membership : ∀ a b, E a b ↔ E' (q a) (q b)) {n : Nat} (formula : Formula n) (v : Fin n → D) :
    formula.eval E v ↔ formula.eval E' (q ∘ v) := by
  induction formula with
  | mem i j => exact membership _ _
  | eq i j => exact q.injective.eq_iff.symm
  | bot => rfl
  | imp p r hp hr => simp only [eval, hp v, hr v]
  | ex body induction =>
    simp only [eval]
    have assignments (x : D) : q ∘ Fin.cases x v = Fin.cases (q x) (q ∘ v) := by
      funext k
      cases k using Fin.cases <;> rfl
    constructor
    · rintro ⟨x, witnesses⟩
      refine ⟨q x, ?_⟩
      rw [← assignments x]
      exact (induction _).mp witnesses
    · rintro ⟨w, witnesses⟩
      let x := q.symm w
      have exactX : q x = w := q.apply_symm_apply w
      refine ⟨x, (induction _).mpr ?_⟩
      rw [assignments x, exactX]
      exact witnesses

variable {V : Type u} {M : Type v} [SetStructure V] [SetStructure M]

theorem equiv_realize (e : V ≃ M) (edges : ∀ a b, a ∈ b ↔ e a ∈ e b)
    {n : Nat} (φ : SetTheorySemisentence n) (env : Fin n → V) : φ.Evalb env ↔ φ.Evalb (e ∘ env) := by
  let f := lower φ id Empty.elim
  have left : f.eval (· ∈ ·) env ↔ φ.Evalb env := by
    simpa only [f,Semiformula.Evalb.eq_1,Function.comp_id,Empty.eq_elim] using lower_eval (V := V) φ id Empty.elim env
  have right : f.eval (· ∈ ·) (e ∘ env) ↔ φ.Evalb (e ∘ env) := by
    simpa only [f,Semiformula.Evalb.eq_1,Function.comp_id,Empty.eq_elim] using lower_eval (V := M) φ id Empty.elim (e ∘ env)
  exact left.symm.trans ((Formula.eval_equiv e (· ∈ ·) (· ∈ ·) edges f env).trans right)

end OpenTuring.FirstOrder.MembershipFragment
