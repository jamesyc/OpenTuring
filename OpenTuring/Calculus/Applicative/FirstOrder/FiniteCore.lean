module
public import OpenTuring.Calculus.Applicative.FirstOrder.Numerical
public import OpenTuring.Calculus.Applicative.FirstOrder.CoreModels
public import OpenTuring.Calculus.Applicative.FirstOrder.Herbrand
public import OpenTuring.Calculus.Applicative.InternalSplitting.Tables
public import OpenTuring.FirstOrder.InternalBooleanEvaluation.Soundness

/-! Internal finite satisfaction of the core applicative theory. A proper
numerical congruence is extended for exactly the pairs in the finite Herbrand
expansion. Its finite truth table then contradicts internal cut-free soundness.
No global splitting model or external interpretation of nonstandard proofs is
used. -/
@[expose] public section
namespace OpenTuring.Calculus.Applicative.FirstOrder.NumericalPresentation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.InternalHerbrand OpenTuring.FirstOrder.InternalPropositional
open OpenTuring.FirstOrder.InternalBooleanEvaluation
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (p : NumericalPresentation (V := V))

theorem pair_key (left right : Bootstrapping.Term V language) :
    p.keys.key 2 0 (SemitermVec.val ![left,right]) = ⟪p.termValue left,p.termValue right⟫ := by
  change ⟪(p.algebra.evalVec language 2 0 ((1 : Nat) : V) (SemitermVec.val ![left,right])).[0],
    (p.algebra.evalVec language 2 0 ((1 : Nat) : V) (SemitermVec.val ![left,right])).[1]⟫ = _
  have evaluated := p.algebra.evalVec_typed ![left,right] 0 (1 : V)
  simp only [Nat.cast_succ,Nat.cast_zero,zero_add,one_add_one_eq_two,Nat.cast_one] at evaluated ⊢
  rw [evaluated]
  simp [termValue,Matrix.vecHead,Matrix.vecTail]

theorem split_request_mem (arguments : Fin 4 → Bootstrapping.Term V language) :
    ⟪p.termValue (arguments 0),p.termValue (arguments 1)⟫ ∈ p.keys.support
      ((⌜Syntax.coreBody .split⌝ : Bootstrapping.Semiformula V language 4).subst arguments).val := by
  have leftCode : ((⌜Syntax.related Syntax.x Syntax.y⌝ : Bootstrapping.Semiformula V language 4).subst arguments).val =
      ^rel (2 : V) 0 (SemitermVec.val ![arguments 0,arguments 1]) := by
    change ((Bootstrapping.Semiformula.rel RelationSymbol.related
      ![Bootstrapping.Semiterm.bvar 0,Bootstrapping.Semiterm.bvar 1]).subst arguments).val = _
    simp
    rfl
  simp only [Syntax.coreBody,LCWQIsoGödelQuote.or,Bootstrapping.Semiformula.substs_or,
    Bootstrapping.Semiformula.val_or]
  rw [p.keys.support_or (Bootstrapping.Semiformula.isUFormula _) (Bootstrapping.Semiformula.isUFormula _)]
  apply mem_cup_iff.mpr
  left
  have relation : language.IsRel (2 : V) 0 := by
    change V ⊧/![2,0] relationRecognition.formula.val
    simp [relationRecognition]
  have terms : IsUTermVec language (2 : V) (SemitermVec.val ![arguments 0,arguments 1]) := by
    simpa only [Nat.cast_succ,Nat.cast_zero,zero_add,one_add_one_eq_two,Nat.cast_one]
      using SemitermVec.isUTermVec ![arguments 0,arguments 1]
  rw [leftCode,p.keys.support_rel relation terms,mem_singleton_iff,p.pair_key]

theorem negative_support {n : Nat} (body : Semisentence language n)
    (arguments : Fin n → Bootstrapping.Term V language) :
    p.keys.support ((⌜∼body⌝ : Bootstrapping.Semiformula V language n).subst arguments).val =
      p.keys.support ((⌜body⌝ : Bootstrapping.Semiformula V language n).subst arguments).val := by
  simp only [LCWQIsoGödelQuote.neg,Bootstrapping.Semiformula.substs_neg,Bootstrapping.Semiformula.val_neg]
  exact p.keys.support_neg (Bootstrapping.Semiformula.isUFormula _)

theorem negative_false (R : V → V → Prop) {n : Nat} (body : Semisentence language n)
    (shape : body.Open) (arguments : Fin n → Bootstrapping.Term V language) (table : V)
    (correct : ∀ key ∈ p.keys.support ((⌜∼body⌝ : Bootstrapping.Semiformula V language n).subst arguments).val,
      key ∈ table ↔ R (π₁ key) (π₂ key))
    (holds : body.Eval (s := structureOf p.operations R) (fun i => p.termValue (arguments i)) Empty.elim) :
    p.keys.eval table ((⌜∼body⌝ : Bootstrapping.Semiformula V language n).subst arguments).val ≠ 1 := by
  intro trueValue
  have negative := (p.instance_eval R (∼body) (by simpa using shape) arguments table correct).mp trueValue
  have excludes : ¬body.Eval (s := structureOf p.operations R)
      (fun i => p.termValue (arguments i)) Empty.elim := by simpa using negative
  exact excludes holds

theorem core_true {base : V → V → Prop} {testers : V}
    (good : p.signature.Good base testers) (clause : CoreClause)
    (arguments : Fin 4 → Bootstrapping.Term V language)
    (split : clause = .split → p.signature.Resolved base testers
      (p.termValue (arguments 0)) (p.termValue (arguments 1))) :
    (Syntax.coreBody clause).Eval (s := structureOf p.operations (p.signature.relationFamily base testers))
      (fun i => p.termValue (arguments i)) Empty.elim := by
  apply (coreBody_value p.operations _ clause _).mpr
  let values (i : Fin 4) : {x : V // 0 < x} := ⟨p.termValue (arguments i),p.termValue_positive (arguments i)⟩
  cases clause with
  | reflexive => exact good.congruence.refl (values 0)
  | symmetric => exact fun h => good.congruence.sym (x := values 0) (y := values 1) h
  | transitive => exact fun h => good.congruence.tr (x := values 0) (y := values 1) (z := values 2) h.1 h.2
  | application =>
    exact fun h => good.congruence.ap
      (x := values 0) (y := values 1) (u := values 2) (v := values 3) h.1 h.2
  | constant => exact good.laws.k (values 0) (values 1)
  | substitution => exact good.laws.b (values 0) (values 1) (values 2)
  | diagonal => exact good.laws.diag (values 0) (values 1)
  | lens => exact good.laws.lens (values 0) (values 1) (values 2)
  | separated => exact good.separate
  | split =>
    rcases split rfl with same | constant
    · exact .inl same
    · exact .inr (constant _ _ (p.termValue_positive (arguments 2)) (p.termValue_positive (arguments 3)))

theorem core_instance_false {base : V → V → Prop} {testers table result : V}
    (good : p.signature.Good base testers)
    (splits : ∀ key ∈ p.keys.sequentSupport result, 0 < π₁ key → 0 < π₂ key →
      p.signature.Resolved base testers (π₁ key) (π₂ key))
    (tableSpec : ∀ key ∈ p.keys.sequentSupport result,
      key ∈ table ↔ p.signature.relationFamily base testers (π₁ key) (π₂ key))
    (clause : CoreClause) (arguments : Fin 4 → Bootstrapping.Term V language)
    (member : ((⌜∼Syntax.coreBody clause⌝ : Bootstrapping.Semiformula V language 4).subst arguments).val ∈ result) :
    p.keys.eval table ((⌜∼Syntax.coreBody clause⌝ : Bootstrapping.Semiformula V language 4).subst arguments).val ≠ 1 := by
  apply p.negative_false (p.signature.relationFamily base testers) (Syntax.coreBody clause)
    (Syntax.body_open (.inl clause)) arguments table
  · intro key inside
    exact tableSpec key (p.keys.support_subset_sequentSupport member inside)
  · apply p.core_true good clause arguments
    intro same
    subst clause
    have request := p.split_request_mem arguments
    rw [←p.negative_support (Syntax.coreBody .split) arguments] at request
    have present := p.keys.support_subset_sequentSupport member request
    have resolved := splits _ present
      (by simpa using p.termValue_positive (arguments 0))
      (by simpa using p.termValue_positive (arguments 1))
    simpa using resolved

theorem core_not_refutable {base : V → V → Prop} (defined : ℒₒᵣ-relation base)
    (congruence : Splitting.Congruence p.signature.positiveSignature (fun x y => base x.val y.val))
    (laws : Splitting.PositiveLaws p.signature.positiveSignature (fun x y => base x.val y.val))
    (proper : Splitting.Proper (fun x y : {x : V // 0 < x} => base x.val y.val)) :
    ¬Provable coreTheory (^⊥ : V) := by
  intro proof
  obtain ⟨result,derivation,instances⟩ := core_herbrand_instances_of_refutation proof
  obtain ⟨testers,table,good,splits,tableSpec⟩ := p.signature.finite_table defined congruence laws proper
    (p.keys.sequentSupport result)
  have shapes : QuantifierFreeSequent language result := by
    intro q member
    obtain ⟨clause,_,arguments,rfl⟩ := instances q member
    exact quantifierFree_quote_subst (∼Syntax.coreBody clause)
      (by simpa [Syntax.body] using Syntax.body_open (.inl clause)) arguments
  obtain ⟨q,member,trueValue⟩ := p.keys.sequent_sound p.keys_shift table derivation shapes
  obtain ⟨clause,_,arguments,eq⟩ := instances q member
  subst q
  exact p.core_instance_false good splits tableSpec clause arguments member trueValue

end OpenTuring.Calculus.Applicative.FirstOrder.NumericalPresentation
