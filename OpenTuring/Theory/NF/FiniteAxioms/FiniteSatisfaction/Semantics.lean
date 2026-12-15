module
public import OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction.Syntax
public import OpenTuring.SetTheory.Omega.ModelStructure

/-! Semantics of the bounded finite-satisfaction checker in an arbitrary
ZF model. All numeric assignments range over that model's internal omega,
including nonstandard elements. No truth or satisfiability premise is used
to establish the calibration. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder
open OpenTuring.OmegaInterpretation
open Numerical
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model V

def valuation {n : Nat} (numbers : Fin n → N) (truth cutoff : V) : Fin (n+2) → V :=
  Fin.append (fun i => (numbers i).val) ![truth,cutoff]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem valuation_number {n : Nat} (numbers : Fin n → N) (truth cutoff : V) (i : Fin n) :
    valuation numbers truth cutoff (i.castAdd 2) = (numbers i).val := by
  simp [valuation]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem valuation_truth {n : Nat} (numbers : Fin n → N) (truth cutoff : V) :
    valuation numbers truth cutoff ⟨n,by omega⟩ = truth := by
  change valuation numbers truth cutoff (Fin.natAdd n (0 : Fin 2)) = truth
  simp [valuation]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem valuation_cutoff {n : Nat} (numbers : Fin n → N) (truth cutoff : V) :
    valuation numbers truth cutoff ⟨n+1,by omega⟩ = cutoff := by
  change valuation numbers truth cutoff (Fin.natAdd n (1 : Fin 2)) = cutoff
  simp [valuation]

theorem graph_value {n : Nat} (term : ArithmeticSemiterm Empty n) (numbers : Fin n → N) (value : V) :
    (arithmeticTranslation.Dom value ∧
      (arithmeticTranslation.varEqual term).Evalb (value :> fun i => (numbers i).val)) ↔
        value = (term.val numbers Empty.elim).val := by
  constructor
  · rintro ⟨domain,graph⟩
    let point : N := ⟨value,domain⟩
    have reading := DirectTranslation.Model.eval_varEqual_iff
      (π := arithmeticTranslation) (M := V) (t := term) (y := point)
      (x := numbers) (ε := Empty.elim)
    rw [interpreted_structure_eq_standard] at reading
    simp only [Empty.eq_elim] at reading
    exact congrArg DirectTranslation.Model.val (reading.mp graph)
  · intro same
    subst value
    refine ⟨(term.val numbers Empty.elim).dom,?_⟩
    have reading := DirectTranslation.Model.eval_varEqual_iff
      (π := arithmeticTranslation) (M := V) (t := term) (y := term.val numbers Empty.elim)
      (x := numbers) (ε := Empty.elim)
    rw [interpreted_structure_eq_standard] at reading
    simp only [Empty.eq_elim] at reading
    exact reading.mpr trivial

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem graph_assignment {n : Nat} (numbers : Fin n → N) (truth cutoff value : V) :
    (value :> valuation numbers truth cutoff) ∘ Fin.castAdd 2 =
      value :> fun i => (numbers i).val := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact valuation_number numbers truth cutoff i

theorem numberMember_value {n : Nat} (term : ArithmeticSemiterm Empty n)
    (target : Fin (n+2)) (numbers : Fin n → N) (truth cutoff : V) :
    (numberMember term target).Evalb (valuation numbers truth cutoff) ↔
      (term.val numbers Empty.elim).val ∈ valuation numbers truth cutoff target := by
  simp only [numberMember, Semiformula.eval_ex, LogicalConnective.HomClass.map_and,
    Semiformula.eval_map, graph_assignment, Empty.eq_elim]
  change (∃ value, arithmeticTranslation.Dom value ∧
    (arithmeticTranslation.varEqual term).Evalb (value :> fun i => (numbers i).val) ∧
      value ∈ valuation numbers truth cutoff target) ↔ _
  constructor
  · rintro ⟨value,inDomain,graph,member⟩
    exact (graph_value term numbers value).mp ⟨inDomain,graph⟩ ▸ member
  · intro member
    have graph := (graph_value term numbers _).mpr rfl
    exact ⟨_,graph.1,graph.2,member⟩

theorem trueAtom_value {n : Nat} (term : ArithmeticSemiterm Empty n)
    (numbers : Fin n → N) (truth cutoff : V) :
    (trueAtom term).Evalb (valuation numbers truth cutoff) ↔
      (term.val numbers Empty.elim).val ∈ truth := by
  simpa only [trueAtom,valuation_truth] using numberMember_value term ⟨n,by omega⟩ numbers truth cutoff

theorem belowAtom_value {n : Nat} (term : ArithmeticSemiterm Empty n)
    (numbers : Fin n → N) (truth cutoff : V) :
    (belowAtom term).Evalb (valuation numbers truth cutoff) ↔
      (term.val numbers Empty.elim).val ∈ cutoff := by
  simpa only [belowAtom,valuation_cutoff] using numberMember_value term ⟨n+1,by omega⟩ numbers truth cutoff

def truthPredicate (truth : V) : N → Prop := fun n => n.val ∈ truth

theorem matrix_value {n : Nat} (formula : Semisentence language n)
    (qf : quantifierFree formula = true) (numbers : Fin n → N) (truth cutoff : V) :
    (matrix formula).Evalb (valuation numbers truth cutoff) ↔
      formula.Evalb (s := structureOf (signature (truthPredicate truth))) numbers := by
  induction formula using Semiformula.rec' with
  | hrel symbol arguments =>
    rw [matrix,trueAtom_value,atomTerm_value (truthPredicate truth)]
    cases symbol <;> rfl
  | hnrel symbol arguments =>
    rw [matrix,LogicalConnective.HomClass.map_neg,trueAtom_value,atomTerm_value (truthPredicate truth)]
    cases symbol <;> rfl
  | hverum => rfl
  | hfalsum => rfl
  | hand first second ih jh =>
    have valid : quantifierFree first = true ∧ quantifierFree second = true := by
      simpa [quantifierFree] using qf
    exact and_congr (ih valid.1 numbers) (jh valid.2 numbers)
  | hor first second ih jh =>
    have valid : quantifierFree first = true ∧ quantifierFree second = true := by
      simpa [quantifierFree] using qf
    exact or_congr (ih valid.1 numbers) (jh valid.2 numbers)
  | hall formula ih => cases qf
  | hexs formula ih => cases qf

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem conjunction_value {n : Nat} (formulas : List (SetTheorySemisentence n)) (bound : Fin n → V) :
    (conjunction formulas).Evalb bound ↔ ∀ formula ∈ formulas, formula.Evalb bound := by
  induction formulas with
  | nil => simp [conjunction]
  | cons formula formulas ih =>
    change (formula.Evalb bound ∧ (conjunction formulas).Evalb bound) ↔ _
    rw [ih]
    simp

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem appended_assignment (numbers : Fin 4 → N) (truth cutoff : V) :
    Matrix.appendr (fun i => (numbers i).val) ![truth,cutoff] = valuation numbers truth cutoff := by
  funext i
  refine Fin.addCases (m := 4) (n := 2) (fun j => ?_) (fun j => ?_) i
  · change Matrix.appendr (fun i => (numbers i).val) ![truth,cutoff] (j.addCast 2) = _
    simp
  · have index : Fin.natAdd 4 j = j.addNat 4 := Fin.ext (Nat.add_comm 4 j.val)
    calc
      Matrix.appendr (fun i => (numbers i).val) ![truth,cutoff] (Fin.natAdd 4 j) =
          Matrix.appendr (fun i => (numbers i).val) ![truth,cutoff] (j.addNat 4) := congrArg _ index
      _ = ![truth,cutoff] j := Matrix.appeendr_addNat _ _ j
      _ = valuation numbers truth cutoff (Fin.natAdd 4 j) := by simp [valuation]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem numberGuards_value (values : Fin 4 → V) (truth cutoff : V) :
    numberGuards.Evalb (Matrix.appendr values ![truth,cutoff]) ↔
      ∀ i, arithmeticTranslation.Dom (values i) := by
  have index (i : Fin 4) : Matrix.appendr values ![truth,cutoff] (i.castAdd 2) = values i := by
    change Matrix.appendr values ![truth,cutoff] (i.addCast 2) = values i
    exact Matrix.appeendr_addCast _ _ i
  simp [numberGuards, Semiformula.Operator.operator, DirectTranslation.Dom,
    Semiformula.Operator.val,index]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem forall_numeric_assignments (P : (Fin 4 → V) → Prop) :
    (∀ values, (∀ i, arithmeticTranslation.Dom (values i)) → P values) ↔
      ∀ numbers : Fin 4 → N, P (fun i => (numbers i).val) :=
  ⟨fun all numbers => all _ (fun i => (numbers i).dom),
    fun all values domains => all (fun i => ⟨values i,domains i⟩)⟩

def ClauseSatisfied (clause : Clause) (truth cutoff : V) : Prop :=
  ∀ numbers : Fin 4 → N,
    (∀ atom ∈ support clause, (atom.val numbers Empty.elim).val ∈ cutoff) →
      (Syntax.body clause).Evalb (s := structureOf (signature (truthPredicate truth))) numbers

theorem clause_value (clause : Clause) (truth cutoff : V) :
    (clauseDef clause).Evalb ![truth,cutoff] ↔ ClauseSatisfied clause truth cutoff := by
  simp only [clauseDef, Semiformula.eval_allItr, LogicalConnective.HomClass.map_imply,
    numberGuards_value]
  change (∀ values : Fin 4 → V, (∀ i, arithmeticTranslation.Dom (values i)) → _) ↔ _
  rw [forall_numeric_assignments]
  simp only [appended_assignment]
  unfold ClauseSatisfied
  apply forall_congr' fun numbers => ?_
  rw [matrix_value _ (clause_quantifierFree clause)]
  apply imp_congr ?_ Iff.rfl
  simp [conjunction_value,belowAtom_value]

def Satisfied (truth cutoff : V) : Prop := ∀ clause, ClauseSatisfied clause truth cutoff

theorem sat_value (truth cutoff : V) : satDef.Evalb ![truth,cutoff] ↔ Satisfied truth cutoff := by
  simp only [satDef,conjunction_value,List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
  constructor
  · intro holds clause
    exact (clause_value clause truth cutoff).mp (holds clause (clauses_complete clause))
  · intro holds clause _
    exact (clause_value clause truth cutoff).mpr (holds clause)

theorem sat_number_value (truth : V) (cutoff : N) :
    satDef.Evalb ![truth,cutoff.val] ↔
      ∀ clause, ∀ numbers : Fin 4 → N,
        (∀ atom ∈ support clause, atom.val numbers Empty.elim < cutoff) →
          (Syntax.body clause).Evalb (s := structureOf (signature (truthPredicate truth))) numbers := by
  simpa only [Satisfied,ClauseSatisfied,lt_iff_mem] using sat_value truth cutoff.val

end OpenTuring.Theory.NF.FiniteAxioms.FiniteSatisfaction
