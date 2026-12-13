module
public import OpenTuring.Calculus.CGB2.Named.Completeness

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Named.Debruijn
open OpenTuring.ClassicalProof.Named

/-- A closed added axiom can be moved into the local hypotheses. Closedness
is what preserves universal introduction, including binders already in `p`. -/
theorem closed_axiom_context {Ax : FOFormula → Prop} {p q : FOFormula}
    (closed : ∀ x, p.hasFree x = false) {Γ : List FOFormula}
    (proof : ND (fun r => Ax r ∨ r = p) Γ q) : ND Ax (p :: Γ) q := by
  induction proof with
  | ax h =>
    rcases h with h | rfl
    · exact .ax h
    · exact ND.hyp0
  | hyp h => exact .hyp (List.mem_cons_of_mem _ h)
  | weaken sub _ ih =>
    apply ND.weaken _ ih
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sub r hr)
  | impI _ ih =>
    apply ND.impI
    apply ND.weaken _ ih
    intro r hr
    simpa only [List.mem_cons, or_left_comm] using hr
  | impE _ _ ih₁ ih₂ => exact .impE ih₁ ih₂
  | efq => exact .efq
  | dne => exact .dne
  | allI fresh _ ih =>
    apply ND.allI_free _ ih
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact closed _
    · exact FOFormula.hasFree_eq_false_of_usesVar (fresh r hr)
  | allE hx hy _ ih => exact .allE hx hy ih
  | allDist => exact .allDist
  | eqRefl x => exact .eqRefl x
  | eqTrans x y z => exact .eqTrans x y z
  | eqMemL x y z => exact .eqMemL x y z
  | eqMemR x y z => exact .eqMemR x y z

/-- Semantic consequence completeness needs only countable models. -/
theorem countable_named_complete {Ax : FOFormula → Prop} {p : FOFormula}
    (closed : ∀ x, p.hasFree x = false)
    (valid : ∀ (V : Type) (mem : V → V → Prop),
      Nonempty (OpenTuring.Logic.FirstOrder.Expanded.Listing V) →
      (∀ q, Ax q → ∀ s : Nat → V, OpenTuring.Calculus.CGB2.Named.Semantics.eval mem q s) →
      ∀ s : Nat → V, OpenTuring.Calculus.CGB2.Named.Semantics.eval mem p s) : ND Ax [] p := by
  classical
  by_contra unprovable
  have consistent : ¬ND (fun q => Ax q ∨ q = p.not) [] .bot := by
    intro proof
    apply unprovable
    apply ND.byContra
    exact closed_axiom_context (fun x => by simp [FOFormula.hasFree, closed x]) proof
  obtain ⟨V, mem, ⟨listing⟩, model⟩ := countable_named_model consistent
  exact model p.not (Or.inr rfl) listing.get
    (valid V mem ⟨listing⟩ (fun q hq => model q (Or.inl hq)) listing.get)

/-- A closed formula true in every nonempty model of the named axioms is
provable in their actual natural-deduction calculus. -/
theorem named_complete {Ax : FOFormula → Prop} {p : FOFormula}
    (closed : ∀ x, p.hasFree x = false)
    (valid : ∀ (V : Type) (mem : V → V → Prop), Nonempty V →
      (∀ q, Ax q → ∀ s : Nat → V, OpenTuring.Calculus.CGB2.Named.Semantics.eval mem q s) →
      ∀ s : Nat → V, OpenTuring.Calculus.CGB2.Named.Semantics.eval mem p s) : ND Ax [] p :=
  countable_named_complete closed (fun V mem ⟨listing⟩ => valid V mem ⟨listing.get 0⟩)

end OpenTuring.Calculus.CGB2.Named.Debruijn
