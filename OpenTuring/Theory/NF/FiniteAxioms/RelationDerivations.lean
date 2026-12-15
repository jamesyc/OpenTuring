module
public import OpenTuring.Theory.NF.FiniteAxioms.RelationRules
public import OpenTuring.Theory.NF.FiniteAxioms.OperationSemantics
public import OpenTuring.Theory.NF.FiniteAxioms.CoreModels
public import Foundation.FirstOrder.LK.Completeness.CounterModel

/-! Derivations of a fixed finite stock of relation identities.
Completeness is used only here, to select one external derivation for each
of the twenty-four fixed closed sentences. No input formula, stratification
certificate, or internal derivation is compiled by completeness. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.RelationRule
open FFL FFL.FirstOrder
open CoreDerivations OperationSyntax

theorem body_valid {A : Type u} {s : Signature A} (laws : CoreLaws s)
    (rule : RelationRule) (env : Fin rule.arity → A) :
    @Semiformula.Evalb language A rule.arity (structureOf s) env rule.body := by
  classical
  cases rule with
  | singletonEquality =>
    simp [body,equal]
    exact laws.raw_singleton_eq (env 0) (env 1)
  | pairEquality =>
    simp [body,equal]
    exact laws.raw_pair_eq (env 0) (env 1) (env 2) (env 3)
  | pairs =>
    simp [body,equal,member]
    exact laws.raw_mem_pairs (env 0)
  | reverse =>
    simp [body,equal,member]
    exact laws.raw_mem_reverse (env 0) (env 1)
  | reversePair =>
    simp [body,member]
    exact laws.raw_pair_mem_reverse (env 0) (env 1) (env 2)
  | rightCylinderPair =>
    simp [body,member]
    exact laws.raw_pair_mem_rightCylinder (env 0) (env 1) (env 2)
  | product =>
    simp [body,equal,member]
    exact laws.raw_mem_product (env 0) (env 1) (env 2)
  | productPair =>
    simp [body,member]
    exact laws.raw_pair_mem_product (env 0) (env 1) (env 2) (env 3)
  | relationLift =>
    simp [body,equal,member]
    exact laws.raw_mem_relationLift (env 0) (env 1)
  | relationLiftPair =>
    simp [body,member]
    exact laws.raw_pair_mem_relationLift (env 0) (env 1) (env 2)
  | range =>
    simp [body,member]
    exact laws.raw_mem_range (env 0) (env 1)
  | domain =>
    simp [body,member]
    exact laws.raw_mem_domain (env 0) (env 1)
  | singletons =>
    simp [body,equal,member]
    exact laws.raw_mem_singletons (env 0) (env 1)
  | singletonImagePair =>
    simp [body,member]
    exact laws.raw_singleton_mem_singletons (env 0) (env 1)
  | desingletons =>
    simp [body,member]
    exact laws.raw_mem_desingletons (env 0) (env 1)
  | identity =>
    simp [body,equal,member]
    exact laws.raw_mem_identity (env 0)
  | identityPair =>
    simp [body,equal,member]
    exact laws.raw_pair_mem_identity (env 0) (env 1)
  | membershipRelation =>
    simp [body,equal,member]
    exact laws.raw_mem_membershipRelation (env 0)
  | membershipRelationPair =>
    simp [body,member]
    exact laws.raw_pair_mem_membershipRelation (env 0) (env 1)
  | triples =>
    simp [body,equal,member]
    exact laws.raw_mem_triples (env 0)
  | secondLift =>
    simp [body,equal,member]
    exact laws.raw_mem_secondLift (env 0) (env 1)
  | firstLift =>
    simp [body,equal,member]
    simp only [← exists_and_right]
    exact laws.raw_mem_firstLift (env 0) (env 1)
  | compose =>
    simp [body,equal,member]
    exact laws.raw_mem_compose (env 0) (env 1) (env 2)
  | composePair =>
    simp [body,member]
    exact laws.raw_pair_mem_compose (env 0) (env 1) (env 2) (env 3)

theorem consequence (rule : RelationRule) : coreTheory ⊨ rule.sentence := by
  apply consequence_iff.mpr
  intro A inhabited ambient modeled
  let s := signatureOf ambient
  have same : structureOf s = ambient := structureOf_signatureOf ambient
  have satisfies : CoreSatisfies s := by
    apply (coreSatisfies_iff_models s).mpr
    rw [←same] at modeled
    exact modeled
  change @Semiformula.Evalb language A 0 ambient ![] rule.sentence
  rw [←same]
  apply Semiformula.eval_allClosure.mpr
  exact body_valid ((coreSatisfies_iff_laws s).mp satisfies) rule

/-- Select the actual finite LK derivation of this fixed relation identity. -/
noncomputable def derivation (rule : RelationRule) : coreTheory.Proof rule.sentence :=
  Classical.choice (Theory.Proof.small_complete rule.consequence)

end OpenTuring.Theory.NF.FiniteAxioms.RelationRule
