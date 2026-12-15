module
public import OpenTuring.Theory.NF.FiniteAxioms.HerbrandInstances
public import OpenTuring.Theory.NF.FiniteAxioms.LocalReading
public import OpenTuring.Arithmetic.TermDefinability
public import OpenTuring.Arithmetic.FiniteCollection

/-! One internal numerical bound for every finite Herbrand instance.
The support list is the literal clause support, including the additional c3
atom. The finite collection argument ranges over the actual coded expansion,
whose size need not be standard. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.HerbrandBounds
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.InternalProof
open OpenTuring.ArithmeticModel.TermDefinability

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def totalValues {n : Nat} : List (ArithmeticSemiterm Empty n) → V → V
  | [], _ => 0
  | term :: rest, environment => value term environment + totalValues rest environment

instance totalValues_definable {n : Nat} (polynomials : List (ArithmeticSemiterm Empty n)) :
    𝚺ᴬ₁-Function₁ (totalValues (V := V) polynomials) := by
  induction polynomials with
  | nil =>
    change 𝚺ᴬ₁-Function₁ (fun _ : V => 0)
    definability
  | cons term rest ih =>
    let := ih
    change 𝚺ᴬ₁-Function₁ (fun environment : V => value term environment + totalValues rest environment)
    definability

theorem value_le_total {n : Nat} {term : ArithmeticSemiterm Empty n}
    {polynomials : List (ArithmeticSemiterm Empty n)} (member : term ∈ polynomials) (environment : V) :
    value term environment ≤ totalValues polynomials environment := by
  induction polynomials with
  | nil => simp at member
  | cons first rest ih =>
    rcases List.mem_cons.mp member with rfl | member
    · simp [totalValues]
    · exact le_trans (ih member) (by simp [totalValues])

noncomputable def upper (clause : Clause) (environment : V) : V :=
  totalValues (Numerical.support clause) environment + 1

instance upper_definable (clause : Clause) : 𝚺ᴬ₁-Function₁ (upper (V := V) clause) := by
  unfold upper
  definability

theorem support_lt_upper (clause : Clause) {term : ArithmeticSemiterm Empty 4}
    (member : term ∈ Numerical.support clause) (environment : V) :
    value term environment < upper clause environment :=
  lt_of_le_of_lt (value_le_total member environment) (lt_add_one _)

noncomputable def instanceCode (clause : Clause) (arguments : V) : V :=
  neg language (subst language arguments (⌜Syntax.body clause⌝ : V))

instance instanceCode_definable (clause : Clause) :
    𝚺ᴬ₁-Function₁ (instanceCode (V := V) clause) := by
  unfold instanceCode
  definability

def BoundedInstance (bank : List Clause) (formula bound : V) : Prop :=
  ∃ clause ∈ bank, ∃ arguments : V,
    IsTermVec language 4 arguments ∧ formula = instanceCode clause arguments ∧
      upper clause (LocalTerms.terms 4 0 arguments) ≤ bound

theorem boundedInstance_definable (bank : List Clause) :
    𝚺ᴬ₁-Relation (BoundedInstance (V := V) bank) := by
  unfold BoundedInstance
  exact Bounding.HierarchySymbol.Definable.disj₂ bank (fun clause => by definability)

section Normalization
variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem bound_instances (bank : List Clause) (source : V)
    (instances : ∀ q ∈ source, ∃ clause ∈ bank,
      ∃ arguments : Fin 4 → Bootstrapping.Term V language,
        q = ((⌜∼Syntax.body clause⌝ : Bootstrapping.Semiformula V language 4).subst arguments).val) :
    ∃ bound : V, ∀ q ∈ source, ∃ clause ∈ bank, ∃ arguments : V,
      IsTermVec language 4 arguments ∧ q = instanceCode clause arguments ∧
        ∀ term ∈ Numerical.support clause,
          value term (LocalTerms.terms 4 0 arguments) < bound := by
  have defined : ℒₒᵣ-relation (BoundedInstance (V := V) bank) := by
    let := boundedInstance_definable (V := V) bank
    infer_instance
  obtain ⟨bound,uniform⟩ := OpenTuring.ArithmeticModel.finite_witness_bound defined source (by
    intro q member
    obtain ⟨clause,clauseMem,arguments,eq⟩ := instances q member
    refine ⟨upper clause (LocalTerms.terms 4 0 (SemitermVec.val arguments)),
      clause,clauseMem,SemitermVec.val arguments,SemitermVec.isSemitermVec arguments,?_,le_rfl⟩
    simpa [instanceCode,Sentence.quote_eq] using eq)
  refine ⟨bound,?_⟩
  intro q member
  obtain ⟨localBound,below,clause,clauseMem,arguments,typed,eq,upperBound⟩ := uniform q member
  refine ⟨clause,clauseMem,arguments,typed,eq,?_⟩
  intro term termMem
  exact lt_trans (lt_of_lt_of_le (support_lt_upper clause termMem _) upperBound) below

theorem bounded_herbrand_of_refutation (proof : Provable theory (^⊥ : V)) :
    ∃ source bound : V, DerivableBelow (∅ : Theory language) 0 source ∧
      ∀ q ∈ source, ∃ clause ∈ clauses, ∃ arguments : V,
        IsTermVec language 4 arguments ∧ q = instanceCode clause arguments ∧
          ∀ term ∈ Numerical.support clause,
            value term (LocalTerms.terms 4 0 arguments) < bound := by
  obtain ⟨source,checked,instances⟩ := herbrand_instances_of_refutation proof
  obtain ⟨bound,bounded⟩ := bound_instances clauses source instances
  exact ⟨source,bound,checked,bounded⟩

theorem bounded_core_herbrand_of_refutation (proof : Provable coreTheory (^⊥ : V)) :
    ∃ source bound : V, DerivableBelow (∅ : Theory language) 0 source ∧
      ∀ q ∈ source, ∃ clause ∈ coreClauses.map Sum.inl, ∃ arguments : V,
        IsTermVec language 4 arguments ∧ q = instanceCode clause arguments ∧
          ∀ term ∈ Numerical.support clause,
            value term (LocalTerms.terms 4 0 arguments) < bound := by
  obtain ⟨source,checked,instances⟩ := core_herbrand_instances_of_refutation proof
  apply Exists.intro source
  obtain ⟨bound,bounded⟩ := bound_instances (coreClauses.map Sum.inl) source (by
    intro q member
    obtain ⟨clause,clauseMem,arguments,eq⟩ := instances q member
    exact ⟨.inl clause,List.mem_map.mpr ⟨clause,clauseMem,rfl⟩,arguments,eq⟩)
  exact ⟨bound,checked,bounded⟩

end Normalization
end OpenTuring.Theory.NF.FiniteAxioms.HerbrandBounds
