module
public import OpenTuring.Theory.ZF.Adapters.Membership
public import OpenTuring.SetTheory.Membership.OmegaFromInfinity

/-! Assemble the existing ordinary ZF axiom set from neutral membership
operations, its pure schemas, an inductive set, and internal Foundation.
No choice axiom or external well-foundedness hypothesis is used. -/
@[expose] public section
namespace OpenTuring.SetTheory.Membership
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Axioms
variable {V : Type u} {E : V → V → Prop}

theorem zf_model_of_capabilities (operations : Operations E)
    (schemas : Schemas E (PureBinary E)) (infinity : ∃start, Inductive E start)
    (foundation : ∀a, (∃x, E x a) → ∃minimal, E minimal a ∧ ∀y, E y a → ¬E y minimal) :
    OpenTuring.Theory.ZF.Model E := by
  obtain ⟨start,inductiveStart⟩ := infinity
  obtain ⟨omega,omegaSpec⟩ := omega_of_inductive operations.extensional schemas.separation inductiveStart
  intro p axiomMember env
  rcases axiomMember with fixed | separation | replacement
  · rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact eval_fixedRefl E env
    · exact eval_fixedSym E env
    · exact eval_fixedTrans E env
    · exact eval_fixedEqElem E env
    · change ∀a b, (∀x, E x a → E x b) → (∀x, E x b → E x a) → a = b
      exact fun a b forward backward => operations.extensional a b (fun x => ⟨forward x,backward x⟩)
    · exact operations.emptySet
    · simpa only [fixedPair,eval,pushValue,iff_def,Pairing,Arithmetic.Pair] using operations.pairs
    · simpa only [fixedUnion,eval,pushValue,iff_def,Unions] using operations.unionSet
    · simpa only [fixedPower,eval,pushValue,iff_def,Subset] using operations.powerSet
    · simpa only [fixedOmega,eval,pushValue,iff_def,Omega,Inductive,Arithmetic.Empty,Succ] using
        (show ∃w, Omega E w from ⟨omega,omegaSpec⟩)
    · intro a nonempty
      obtain ⟨minimal,inside,least⟩ := foundation a nonempty
      exact ⟨minimal,inside,fun y edge member => least y member edge⟩
  · obtain ⟨n,body,bound,rfl⟩ := separation
    apply eval_allPrefix
    intro assignment
    apply (eval_separation body assignment).mpr
    intro source
    let tail : Nat → V := fun i => assignment (i+1)
    let checked : ScopedFormula (n+2) := ⟨body,bound.mono (by omega)⟩
    have defined : PureBinary E (fun x y => eval E body (pushValue (pushValue tail y) x)) :=
      PureBinary.of_scoped checked tail (fun _ _ => Iff.rfl)
    obtain ⟨result,spec⟩ := schemas.separation _ defined source (assignment 0)
    have agrees : pushValue tail (assignment 0) = assignment := by
      funext i
      cases i <;> rfl
    exact ⟨result,fun x => by simpa only [agrees] using spec x⟩
  · obtain ⟨n,body,bound,rfl⟩ := replacement
    apply eval_allPrefix
    intro assignment
    apply (eval_replacement body assignment).mpr
    dsimp only
    intro unique source
    exact schemas.replacement _
      (PureBinary.of_scoped ⟨body,bound⟩ assignment (fun _ _ => Iff.rfl)) unique source

end OpenTuring.SetTheory.Membership
