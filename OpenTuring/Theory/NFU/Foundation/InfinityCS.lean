module
public import OpenTuring.Theory.NFU.Foundation.Completeness
public import OpenTuring.Theory.NFU.Foundation.Infinity
public import OpenTuring.Theory.NFU.Foundation.Cantorian

/-! The optional NFU + Infinity + full CS source theory. Both extra
sentences remain independently available, and pure NFU does not import this
composition. Completeness only extracts ordinary external derivations. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation
open FFL FFL.FirstOrder

def withInfinityCS : FFL.FirstOrder.Theory language := withCS (withInfinity theory)

instance : theory ⪯ withInfinityCS := Entailment.WeakerThan.ofSubset fun _ member =>
  Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ member)

instance : 𝗘𝗤 language ⪯ withInfinityCS :=
  Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 language ⪯ theory) inferInstance

theorem models_withInfinityCS_iff {V : Type u} [Nonempty V] [ambient : Tarski.Structure language V]
    [Tarski.Structure.Eq language V] :
    V↓[language] ⊧* withInfinityCS ↔
      NFU.SetModel (setPredicate ambient) (membership ambient) ∧
        OpenTuring.SetTheory.Membership.AdjunctionInfinity (membership ambient) ∧
          OpenTuring.SetTheory.Cantorian.Axiom (membership ambient) := by
  rw [withInfinityCS,models_withCS_iff,models_withInfinity_iff,models_theory_iff]
  exact and_assoc

theorem withInfinityCS_complete {p : NFU.Formula} (closed : p.Closed)
    (valid : ∀(V : Type) (S : V → Prop) (E : V → V → Prop), Nonempty V →
      NFU.SetModel S E → OpenTuring.SetTheory.Membership.AdjunctionInfinity E →
        OpenTuring.SetTheory.Cantorian.Axiom E → ∀env : Nat → V, p.eval S E env) :
    withInfinityCS ⊢ ofFormula p closed := by
  apply Theory.Proof.complete_on_eq_models
  intro V inhabited ambient equality axioms
  let := inhabited
  let := ambient
  let := equality
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  exact (ofFormula_models p closed (fun _ => Classical.choice inhabited)).mpr
    (valid V (setPredicate ambient) (membership ambient) inhabited model infinity cs _)

end OpenTuring.Theory.NFU.Foundation
