module
public import OpenTuring.Calculus.Applicative.FirstOrder.FiniteCore
public import OpenTuring.Calculus.Applicative.FirstOrder.ReadbackModels

/-! The optional readback equations persist through the internally finite
congruence splitting. They extend the core internal non-refutability theorem
without changing its arithmetic truth-table or proof-soundness construction. -/
@[expose] public section
namespace OpenTuring.Calculus.Applicative.FirstOrder.NumericalPresentation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.InternalHerbrand OpenTuring.FirstOrder.InternalPropositional
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (p : NumericalPresentation (V := V))

theorem readback_true {base : V → V → Prop} {testers : V}
    (good : p.signature.Good base testers)
    (readback : ReadbackLaws p.positiveOperations (fun x y => base x.val y.val))
    (clause : ReadbackClause) (arguments : Fin 4 → Bootstrapping.Term V language) :
    (Syntax.readbackBody clause).Eval (s := structureOf p.operations (p.signature.relationFamily base testers))
      (fun i => p.termValue (arguments i)) Empty.elim := by
  apply (readbackBody_value p.operations _ clause _).mpr
  let values (i : Fin 4) : {x : V // 0 < x} := ⟨p.termValue (arguments i),p.termValue_positive (arguments i)⟩
  have retained := readback.weaken good.contains
  cases clause with
  | header => exact retained.header (values 0) (values 1)
  | retrieval => exact retained.retrieval (values 0)
  | diagonal => exact retained.diagonal (values 0) (values 1)

theorem readback_not_refutable {base : V → V → Prop} (defined : ℒₒᵣ-relation base)
    (congruence : Splitting.Congruence p.signature.positiveSignature (fun x y => base x.val y.val))
    (laws : Splitting.PositiveLaws p.signature.positiveSignature (fun x y => base x.val y.val))
    (proper : Splitting.Proper (fun x y : {x : V // 0 < x} => base x.val y.val))
    (readback : ReadbackLaws p.positiveOperations (fun x y => base x.val y.val)) :
    ¬Provable readbackTheory (^⊥ : V) := by
  intro proof
  obtain ⟨result,derivation,instances⟩ := herbrand_instances_of_refutation proof
  obtain ⟨testers,table,good,splits,tableSpec⟩ := p.signature.finite_table defined congruence laws proper
    (p.keys.sequentSupport result)
  have shapes : QuantifierFreeSequent language result := by
    intro q member
    obtain ⟨clause,_,arguments,rfl⟩ := instances q member
    exact quantifierFree_quote_subst (∼Syntax.body clause)
      (by simpa using Syntax.body_open clause) arguments
  obtain ⟨q,member,trueValue⟩ := p.keys.sequent_sound p.keys_shift table derivation shapes
  obtain ⟨clause,_,arguments,eq⟩ := instances q member
  subst q
  cases clause with
  | inl clause => exact p.core_instance_false good splits tableSpec clause arguments member trueValue
  | inr clause =>
    exact p.negative_false (p.signature.relationFamily base testers) (Syntax.readbackBody clause)
      (Syntax.body_open (.inr clause)) arguments table
      (fun key inside => tableSpec key (p.keys.support_subset_sequentSupport member inside))
      (p.readback_true good readback clause arguments) trueValue

end OpenTuring.Calculus.Applicative.FirstOrder.NumericalPresentation
