module
public import OpenTuring.Theory.NF.FiniteAxioms.LocalAtoms
public import OpenTuring.FirstOrder.InternalPropositional.Formulas
public import OpenTuring.FirstOrder.ClosedQuotation

/-! Numerical grounding of internally coded WK atoms. A client supplies a
definable formula for reading one number in its target language. The numeric
evaluation, free-parameter invariance, and fixed-matrix specialization are
proved here independently of the target theory or any satisfaction axiom. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.LocalReading
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.InternalPropositional

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {Target : Language} [Target.Encodable] [Target.LORDefinable]

noncomputable def atomGraph (readGraph : 𝚺ᴬ₁.Semisentence 2) : 𝚺ᴬ₁.Semisentence 4 :=
  .mkSigma “out arity symbol arguments.
    ∃ number, !LocalAtoms.atomGraph number 0 symbol arguments ∧ !readGraph out number”

noncomputable def assignment (read : V → V) (readGraph : 𝚺ᴬ₁.Semisentence 2)
    (defined : 𝚺ᴬ₁-Function₁ read via readGraph)
    (formed : ∀ number, IsFormula Target (read number)) : AtomAssignment language Target V where
  graph := atomGraph readGraph
  value _ symbol arguments := read (LocalAtoms.atom 0 symbol arguments)
  defined := .mk fun v => by simp [atomGraph,LocalAtoms.atom_defined.iff,defined.iff]
  formed _ _ := formed _

theorem assignment_shift (read : V → V) (readGraph : 𝚺ᴬ₁.Semisentence 2)
    (defined : 𝚺ᴬ₁-Function₁ read via readGraph)
    (formed : ∀ number, IsFormula Target (read number)) :
    (assignment read readGraph defined formed).ShiftInvariant := by
  intro arity symbol arguments relation typed
  exact congrArg read (LocalAtoms.atom_shift 0 relation typed)

theorem terms_typed {n : Nat} (arguments : Fin n → Bootstrapping.Term V language) :
    LocalTerms.terms (n : V) 0 (SemitermVec.val arguments) =
      matrixToVec (fun i => LocalTerms.term 0 (arguments i).val) :=
  LocalTerms.algebra.evalVec_typed arguments 0 0

local instance (arity : Nat) : GödelQuote (RelationSymbol arity) V :=
  Bootstrapping.gödelQuoteRel (L := language) arity

theorem atom_substitution {n k : Nat} (symbol : RelationSymbol k)
    (terms : Fin k → ClosedSemiterm language n)
    (arguments : Fin n → Bootstrapping.Term V language) :
    LocalAtoms.atom 0 ⌜symbol⌝
        (SemitermVec.val (fun i => (⌜terms i⌝ : Bootstrapping.Semiterm V language n).subst arguments)) =
      (Numerical.atomTerm symbol terms).val
        (fun i => LocalTerms.term 0 (arguments i).val) Empty.elim := by
  have vector : SemitermVec.val
      (fun i => (⌜terms i⌝ : Bootstrapping.Semiterm V language n).subst arguments) =
      termSubstVec language (k : V) (SemitermVec.val arguments)
        (SemitermVec.val (fun i => (⌜terms i⌝ : Bootstrapping.Semiterm V language n))) := by
    exact SemitermVec.val_substs _ _
  rw [vector,LocalAtoms.atom_subst 0 (codeIn_rel_quote symbol)
    (SemitermVec.isSemitermVec (fun i => (⌜terms i⌝ : Bootstrapping.Semiterm V language n)))
    (SemitermVec.isSemitermVec arguments),terms_typed]
  exact LocalAtoms.atom_quote_closed symbol terms _

/-- Unchecked: quantifier subtrees are replaced by falsum. Use `matrix?`
for arbitrary input; correctness requires an open source formula. -/
noncomputable def matrix (read : V → V) {n : Nat} :
    Semisentence language n → (Fin n → V) → V
  | .rel symbol terms, values => read ((Numerical.atomTerm symbol terms).val values Empty.elim)
  | .nrel symbol terms, values => neg Target (read ((Numerical.atomTerm symbol terms).val values Empty.elim))
  | ⊤, _ => ^⊤
  | ⊥, _ => ^⊥
  | first ⋏ second, values => matrix read first values ^⋏ matrix read second values
  | first ⋎ second, values => matrix read first values ^⋎ matrix read second values
  | ∀¹ _, _ | ∃¹ _, _ => ^⊥

noncomputable abbrev matrix? (read : V → V) {n : Nat}
    (p : Semisentence language n) (values : Fin n → V) :=
  Numerical.readOpen? (fun q => matrix (Target := Target) read q values) p

theorem matrix_formed (read : V → V) (formed : ∀ number, IsFormula Target (read number))
    {n : Nat} (p : Semisentence language n) (shape : p.Open) (values : Fin n → V) :
    IsFormula Target (matrix (Target := Target) read p values) := by
  induction p using FFL.FirstOrder.Semiformula.rec' with
  | hrel symbol terms => exact formed _
  | hnrel symbol terms => exact (formed _).neg
  | hverum => simp [matrix]
  | hfalsum => simp [matrix]
  | hand p q ihp ihq =>
    have parts : p.Open ∧ q.Open := by simpa using shape
    exact IsSemiformula.and.mpr ⟨ihp parts.1 values,ihq parts.2 values⟩
  | hor p q ihp ihq =>
    have parts : p.Open ∧ q.Open := by simpa using shape
    exact IsSemiformula.or.mpr ⟨ihp parts.1 values,ihq parts.2 values⟩
  | hall p _ => simp at shape
  | hexs p _ => simp at shape

theorem matrix_neg (read : V → V) (formed : ∀ number, IsFormula Target (read number))
    {n : Nat} (p : Semisentence language n) (shape : p.Open) (values : Fin n → V) :
    matrix (Target := Target) read (∼p) values = neg Target (matrix (Target := Target) read p values) := by
  induction p using FFL.FirstOrder.Semiformula.rec' with
  | hrel symbol terms => rfl
  | hnrel symbol terms => simp [matrix,(formed _).isUFormula]
  | hverum => simp [matrix]
  | hfalsum => simp [matrix]
  | hand p q ihp ihq =>
    have parts : p.Open ∧ q.Open := by simpa using shape
    simp [matrix,ihp parts.1,ihq parts.2,
      (matrix_formed read formed p parts.1 values).isUFormula,
      (matrix_formed read formed q parts.2 values).isUFormula]
  | hor p q ihp ihq =>
    have parts : p.Open ∧ q.Open := by simpa using shape
    simp [matrix,ihp parts.1,ihq parts.2,
      (matrix_formed read formed p parts.1 values).isUFormula,
      (matrix_formed read formed q parts.2 values).isUFormula]
  | hall p _ => simp at shape
  | hexs p _ => simp at shape

theorem formula_substitution (read : V → V) (readGraph : 𝚺ᴬ₁.Semisentence 2)
    (defined : 𝚺ᴬ₁-Function₁ read via readGraph)
    (formed : ∀ number, IsFormula Target (read number))
    {n : Nat} (p : Semisentence language n) (shape : p.Open)
    (arguments : Fin n → Bootstrapping.Term V language) :
    (assignment read readGraph defined formed).formula
        ((⌜p⌝ : Bootstrapping.Semiformula V language n).subst arguments).val =
      matrix (Target := Target) read p (fun i => LocalTerms.term 0 (arguments i).val) := by
  induction p using FFL.FirstOrder.Semiformula.rec' with
  | hrel symbol terms =>
    change (assignment read readGraph defined formed).formula
      ((Bootstrapping.Semiformula.rel symbol
        (fun i => (⌜terms i⌝ : Bootstrapping.Semiterm V language _))).subst arguments).val = _
    rw [Bootstrapping.Semiformula.substs_rel]
    change (assignment read readGraph defined formed).formula
      (^rel _ ⌜symbol⌝ (SemitermVec.val
        (fun i => (⌜terms i⌝ : Bootstrapping.Semiterm V language _).subst arguments))) = _
    rw [AtomAssignment.formula_rel _ (codeIn_rel_quote symbol) (SemitermVec.isUTermVec _)]
    exact congrArg read (atom_substitution symbol terms arguments)
  | hnrel symbol terms =>
    change (assignment read readGraph defined formed).formula
      ((Bootstrapping.Semiformula.nrel symbol
        (fun i => (⌜terms i⌝ : Bootstrapping.Semiterm V language _))).subst arguments).val = _
    rw [Bootstrapping.Semiformula.substs_nrel]
    change (assignment read readGraph defined formed).formula
      (^nrel _ ⌜symbol⌝ (SemitermVec.val
        (fun i => (⌜terms i⌝ : Bootstrapping.Semiterm V language _).subst arguments))) = _
    rw [AtomAssignment.formula_nrel _ (codeIn_rel_quote symbol) (SemitermVec.isUTermVec _)]
    exact congrArg (neg Target ∘ read) (atom_substitution symbol terms arguments)
  | hverum => simp [matrix]
  | hfalsum => simp [matrix]
  | hand p q ihp ihq =>
    have parts : p.Open ∧ q.Open := by simpa using shape
    simp only [LCWQIsoGödelQuote.and,Bootstrapping.Semiformula.substs_and,
      Bootstrapping.Semiformula.val_and,matrix]
    rw [AtomAssignment.formula_and _ (Bootstrapping.Semiformula.isUFormula _)
      (Bootstrapping.Semiformula.isUFormula _),ihp parts.1,ihq parts.2]
  | hor p q ihp ihq =>
    have parts : p.Open ∧ q.Open := by simpa using shape
    simp only [LCWQIsoGödelQuote.or,Bootstrapping.Semiformula.substs_or,
      Bootstrapping.Semiformula.val_or,matrix]
    rw [AtomAssignment.formula_or _ (Bootstrapping.Semiformula.isUFormula _)
      (Bootstrapping.Semiformula.isUFormula _),ihp parts.1,ihq parts.2]
  | hall p _ => simp at shape
  | hexs p _ => simp at shape

end OpenTuring.Theory.NF.FiniteAxioms.LocalReading
