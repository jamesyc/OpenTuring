module
public import OpenTuring.Theory.NFU.Foundation.PolynomialFacts
public import OpenTuring.Theory.NFU.Foundation.FiniteSatisfaction
public import OpenTuring.FirstOrder.OpenFormulaRecursion

/-! Literal, finite source proofs extracting the forty bounded matrices
from the actual finite-satisfaction checker. These normalize each atom to
the polynomial graph used by the uniform numeral calculator. They do not
assert existence of a satisfaction witness. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.FiniteClauseFacts
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation OpenTuring.Arithmetic.Interpretation
open PartitionNumerals GraphSyntax
open scoped FFL.FirstOrder.Arithmetic

def trueAtom (term : ArithmeticSemiterm Empty 4) : Semisentence language 7 :=
  “e a b c d truth cutoff. !(polynomialMemberDef term) e a b c d truth”

def belowAtom (term : ArithmeticSemiterm Empty 4) : Semisentence language 7 :=
  “e a b c d truth cutoff. !(polynomialMemberDef term) e a b c d cutoff”

/-- Unchecked: quantifier subtrees are replaced by falsum. Use `matrix?`
for arbitrary input; correctness requires an open source formula. -/
def matrix : Semisentence NF.FiniteAxioms.language 4 → Semisentence language 7
  | .rel symbol arguments => trueAtom (NF.FiniteAxioms.Numerical.atomTerm symbol arguments)
  | .nrel symbol arguments => ∼trueAtom (NF.FiniteAxioms.Numerical.atomTerm symbol arguments)
  | ⊤ => ⊤
  | ⊥ => ⊥
  | first ⋏ second => matrix first ⋏ matrix second
  | first ⋎ second => matrix first ⋎ matrix second
  | ∀¹ _ | ∃¹ _ => ⊥

abbrev matrix? (p : Semisentence NF.FiniteAxioms.language 4) :=
  NF.FiniteAxioms.Numerical.readOpen? matrix p

@[simp] theorem matrix_verum : matrix (⊤ : Semisentence NF.FiniteAxioms.language 4) = ⊤ :=
  matrix.eq_3

@[simp] theorem matrix_falsum : matrix (⊥ : Semisentence NF.FiniteAxioms.language 4) = ⊥ :=
  matrix.eq_4

@[simp] theorem matrix_and (first second : Semisentence NF.FiniteAxioms.language 4) :
    matrix (first ⋏ second) = matrix first ⋏ matrix second := matrix.eq_5 first second

@[simp] theorem matrix_or (first second : Semisentence NF.FiniteAxioms.language 4) :
    matrix (first ⋎ second) = matrix first ⋎ matrix second := matrix.eq_6 first second

def conjunction {n : Nat} (formulas : List (Semisentence language n)) : Semisentence language n :=
  formulas.foldr (· ⋏ ·) ⊤

def clauseSentence (clause : NF.FiniteAxioms.Clause) : Sentence language :=
  “∀ e a b c d truth cutoff,
    !predicateDef a → !predicateDef b → !predicateDef c → !predicateDef d →
    !predicateDef cutoff → !graphFixedDef truth → !FiniteSatisfaction.satDef truth cutoff →
    !(conjunction ((NF.FiniteAxioms.Numerical.support clause).map belowAtom)) e a b c d truth cutoff →
    !(matrix (NF.FiniteAxioms.Syntax.body clause)) e a b c d truth cutoff”

section Semantics
variable {V : Type} [Nonempty V] [ambient : Tarski.Structure language V]
variable [Tarski.Structure.Eq language V]
variable (model : NFU.SetModel (setPredicate ambient) (membership ambient))
variable (cs : OpenTuring.SetTheory.Cantorian.Axiom (membership ambient))
variable (infinity : OpenTuring.SetTheory.Membership.AdjunctionInfinity (membership ambient))
variable [model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "N" => arithmeticTranslation.Model model.FixedPoint
include model cs infinity

theorem trueAtom_value (term : ArithmeticSemiterm Empty 4) (marker : V)
    (a b c d : N) (truth : model.FixedPoint) (cutoff : V) :
    (trueAtom term).Evalb ![marker,a.val.val,b.val.val,c.val.val,d.val.val,truth.val,cutoff] ↔
      (term.val ![a,b,c,d] Empty.elim).val ∈ truth := by
  have result := (polynomialMember_value model cs infinity term marker truth.val a b c d).trans
    (PartitionSyntax.membership_value model cs (term.val ![a,b,c,d] Empty.elim).val truth)
  change (polynomialMemberDef term).Evalb ![marker,a.val.val,b.val.val,c.val.val,d.val.val,truth.val] ↔
    (term.val ![a,b,c,d] Empty.elim).val ∈ truth at result
  simpa [trueAtom,Matrix.comp_vecCons''] using result

theorem belowAtom_value (term : ArithmeticSemiterm Empty 4) (marker truth : V)
    (a b c d cutoff : N) :
    (belowAtom term).Evalb ![marker,a.val.val,b.val.val,c.val.val,d.val.val,truth,cutoff.val.val] ↔
      term.val ![a,b,c,d] Empty.elim < cutoff := by
  simpa [belowAtom,Matrix.comp_vecCons''] using (polynomialMember_value model cs infinity term marker cutoff.val.val a b c d).trans
    (numeric_membership_value model cs (term.val ![a,b,c,d] Empty.elim) cutoff)

theorem matrix_value (formula : Semisentence NF.FiniteAxioms.language 4)
    (qf : formula.Open) (marker : V)
    (a b c d : N) (truth : model.FixedPoint) (cutoff : V) :
    (matrix formula).Evalb ![marker,a.val.val,b.val.val,c.val.val,d.val.val,truth.val,cutoff] ↔
      formula.Evalb (s := NF.FiniteAxioms.structureOf (NF.FiniteAxioms.Numerical.signature
        (NF.FiniteAxioms.FiniteSatisfaction.truthPredicate truth))) ![a,b,c,d] := by
  apply OpenTuring.FirstOrder.openFormula_induction (formula := formula) (openFormula := qf)
  · simp only [matrix_verum,LogicalConnective.HomClass.map_top]
  · simp only [matrix_falsum,LogicalConnective.HomClass.map_bot]
  · intro k symbol arguments
    rw [matrix,trueAtom_value model cs infinity,NF.FiniteAxioms.Numerical.atomTerm_value (NF.FiniteAxioms.FiniteSatisfaction.truthPredicate truth)]
    cases symbol <;> rfl
  · intro k symbol arguments
    rw [matrix,LogicalConnective.HomClass.map_neg,trueAtom_value model cs infinity,
      NF.FiniteAxioms.Numerical.atomTerm_value (NF.FiniteAxioms.FiniteSatisfaction.truthPredicate truth)]
    cases symbol <;> rfl
  · intro first second _ _ ih jh
    simpa only [matrix_and,LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq] using and_congr ih jh
  · intro first second _ _ ih jh
    simpa only [matrix_or,LogicalConnective.HomClass.map_or,LogicalConnective.Prop.or_eq] using or_congr ih jh

omit [Nonempty V] [Tarski.Structure.Eq language V] model cs infinity
  [model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem conjunction_value {n : Nat} (formulas : List (Semisentence language n)) (bound : Fin n → V) :
    (conjunction formulas).Evalb bound ↔ ∀ formula ∈ formulas, formula.Evalb bound := by
  induction formulas with
  | nil => simp [conjunction]
  | cons formula formulas ih =>
    change (formula.Evalb bound ∧ (conjunction formulas).Evalb bound) ↔ _
    rw [ih]
    simp

end Semantics

theorem proves_clause (clause : NF.FiniteAxioms.Clause) : withInfinityCS ⊢ clauseSentence clause := by
  apply Theory.Proof.complete_on_eq_models.{0,0}
  intro V inhabited ambient equality axioms
  obtain ⟨model,infinity,cs⟩ := models_withInfinityCS_iff.mp axioms
  let : model.FixedPoint↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := model.fixed_foundationZF cs infinity
  have result : ∀ marker a b c d truth cutoff : V,
      predicateDef.Evalb ![a] → predicateDef.Evalb ![b] →
      predicateDef.Evalb ![c] → predicateDef.Evalb ![d] →
      predicateDef.Evalb ![cutoff] → graphFixedDef.Evalb ![truth] →
      FiniteSatisfaction.satDef.Evalb ![truth,cutoff] →
      (conjunction ((NF.FiniteAxioms.Numerical.support clause).map belowAtom)).Evalb
        ![marker,a,b,c,d,truth,cutoff] →
      (matrix (NF.FiniteAxioms.Syntax.body clause)).Evalb ![marker,a,b,c,d,truth,cutoff] := by
    intro marker a b c d truth cutoff pa pb pc pd pn fixed satisfied support
    obtain ⟨a,rfl⟩ := predicate_has_number model cs infinity a pa
    obtain ⟨b,rfl⟩ := predicate_has_number model cs infinity b pb
    obtain ⟨c,rfl⟩ := predicate_has_number model cs infinity c pc
    obtain ⟨d,rfl⟩ := predicate_has_number model cs infinity d pd
    obtain ⟨cutoff,rfl⟩ := predicate_has_number model cs infinity cutoff pn
    let truthPoint : model.FixedPoint := ⟨truth,((graphFixed_defines model).iff ![truth]).mp fixed⟩
    have bounds : ∀ atom ∈ NF.FiniteAxioms.Numerical.support clause, atom.val ![a,b,c,d] Empty.elim < cutoff := by
      intro atom member
      have holds := (conjunction_value _ _).mp support (belowAtom atom) (List.mem_map.mpr ⟨atom,member,rfl⟩)
      exact (belowAtom_value model cs infinity atom marker truth a b c d cutoff).mp holds
    have validity := (FiniteSatisfaction.sat_number_value model cs infinity truthPoint cutoff).mp satisfied
    exact (matrix_value model cs infinity _ (NF.FiniteAxioms.Syntax.body_open clause)
      marker a b c d truthPoint cutoff.val.val).mpr (validity clause ![a,b,c,d] bounds)
  simpa [clauseSentence,models_iff,Matrix.comp_vecCons''] using result

def sentences : List (Sentence language) := NF.FiniteAxioms.clauses.map clauseSentence

theorem sentence_proof {sentence : Sentence language} (member : sentence ∈ sentences) :
    withInfinityCS ⊢ sentence := by
  obtain ⟨clause,_,rfl⟩ := List.mem_map.mp member
  exact proves_clause clause

end OpenTuring.Theory.NFU.Foundation.FiniteClauseFacts
