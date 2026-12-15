module
public import OpenTuring.Arithmetic.Interpretation.TermFacts
public import OpenTuring.Arithmetic.Interpretation.StandardSyntax

/-! Uniform internal proofs of a predicate at interpreted numerals.

Only three fixed source theorems are needed for the predicate printer.
The arithmetic domain may be guarded: this component does not assume
`InterpFacts.dom_all`, nor induction for the source predicate. Induction
takes place in the ambient arithmetic model on a Sigma-one proof predicate.
-/
@[expose] public section
namespace OpenTuring.Arithmetic.Interpretation.NumeralPrinter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open OpenTuring.FirstOrder.InternalQuantifiers
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open _root_.FFL.FirstOrder.Entailment
open scoped OpenTuring.Arithmetic.Interpretation.ProofTactics

variable {Target : Language} [Target.Encodable] [Target.LORDefinable]

structure PredicateFacts (ι : Interp Target) (P : Semisentence Target 1)
    (U : Theory Target) : Prop where
  zero : U ⊢ “∀ e y, !ι.zero e y → !P y”
  one : U ⊢ “∀ e y, !ι.one e y → !P y”
  addOne : U ⊢ “∀ e a b y, !P a → !ι.one e b → !ι.add e a b y → !P y”

structure ExistenceFacts (ι : Interp Target) (P : Semisentence Target 1)
    (U : Theory Target) : Prop where
  zero : U ⊢ “∀ e, ∃ y, !ι.zero e y”
  one : U ⊢ “∀ e, ∃ y, !ι.one e y”
  addOne : U ⊢ “∀ e a b, !P a → !ι.one e b → ∃ y, !ι.add e a b y”

/-- A fixed arithmetic graph for the numeral-value formula constructor.
The arguments are output formula, marker term code, and numeral index. -/
noncomputable def valueCodeGraph (ι : Interp Target) : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma “result marker n. ∃ term, !numeralGraph term n ∧
    !(CodedRelational.termGraphDef ℒₒᵣ (Graph.blueprint ι)) result marker 0 term”

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable [OpenTuring.FirstOrder.RelationalLanguage Target V]
variable (ι : Interp Target) (P : Semisentence Target 1)

/-- The existing interpreted graph of the actual internally coded numeral. -/
noncomputable def valueCode (marker n : V) : V := G ι marker 0 (numeral n)

instance valueCode_defined : 𝚺ᴬ₁-Function₂ (valueCode ι : V → V → V)
    via valueCodeGraph ι := .mk fun values => by
  simp [valueCodeGraph,valueCode,
    numeral_defined.iff,
    (CodedRelational.termGraph_defined (Source := ℒₒᵣ) (Graph.construction ι)).iff,G]

instance valueCode_definable : 𝚺ᴬ₁-Function₂ (valueCode ι : V → V → V) := by
  unfold valueCode
  definability

omit [OpenTuring.FirstOrder.RelationalLanguage Target V] in
theorem valueCode_semiformula (marker n : V) (valid : IsSemiterm Target 0 marker) :
    IsSemiformula Target 1 (valueCode ι marker n) := by
  simpa [valueCode] using G_semiformula ι valid (numeral n) (numeral_semiterm 0 n)

noncomputable def valueFormula (marker : Bootstrapping.Term V Target) (n : V) :
    Bootstrapping.Semiformula V Target 1 := gr ι marker (𝕹 n)

@[simp] theorem valueFormula_val (marker : Bootstrapping.Term V Target) (n : V) :
    (valueFormula ι marker n).val = valueCode ι marker.val n := rfl

noncomputable def predicateCode (marker n : V) : V :=
  ^∀ imp Target (valueCode ι marker n) (tq P : V)

instance predicateCode_definable :
    𝚺ᴬ₁-Function₂ (predicateCode ι P : V → V → V) := by
  unfold predicateCode
  definability

noncomputable def predicateFormula (marker : Bootstrapping.Term V Target) (n : V) :
    Bootstrapping.Formula V Target :=
  ∀¹ (gr ι marker (𝕹 n) 🡒 (⌜P⌝ : Bootstrapping.Semiformula V Target 1))

theorem predicateFormula_val (marker : Bootstrapping.Term V Target) (n : V) :
    (predicateFormula ι P marker n).val = predicateCode ι P marker.val n := by
  simp [predicateFormula,predicateCode,valueCode,tmpl_val]

variable {ι P} {U : Theory Target} [U.Δ₁]

theorem predicate_zero (facts : PredicateFacts ι P U)
    (marker : Bootstrapping.Term V Target) :
    U.internalize V ⊢ predicateFormula ι P marker 0 := by
  have proof := TProof.specialize!
    (by simpa using internal_provable_of_outer_provable (V := V) facts.zero) marker
  simpa [predicateFormula,Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,
    SemitermVec.q,Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail] using proof

theorem predicate_one (facts : PredicateFacts ι P U)
    (marker : Bootstrapping.Term V Target) :
    U.internalize V ⊢ predicateFormula ι P marker 1 := by
  have proof := TProof.specialize!
    (by simpa using internal_provable_of_outer_provable (V := V) facts.one) marker
  simpa [predicateFormula,Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,
    SemitermVec.q,Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail] using proof

local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := Target)

theorem predicate_succ_positive (facts : PredicateFacts ι P U)
    (marker : Bootstrapping.Term V Target) {n : V} (positive : 0 < n)
    (previous : U.internalize V ⊢ predicateFormula ι P marker n) :
    U.internalize V ⊢ predicateFormula ι P marker (n + 1) := by
  unfold predicateFormula
  rw [numeral_succ_pos' positive]
  apply TProof.all!
  nrm
  apply exs₂_imp!
  nrm
  have prior := TProof.shift! (TProof.shift! (TProof.shift! previous))
  simp only [predicateFormula,Bootstrapping.Semiformula.shift_all,
    Bootstrapping.Semiformula.shift_imp,gr_shift] at prior
  have atValue := TProof.specialize! prior (&'1)
  nrm at atValue
  have step := TProof.specialize₄!
    (by simpa using internal_provable_of_outer_provable (V := V) facts.addOne)
    (&'2) (&'0) (&'1) marker.shift.shift.shift
  simp [Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail] at step
  cl_prover [atValue,step]

/-- The printer handles every element of the ambient arithmetic model,
including its nonstandard indices. It does not use external Nat induction. -/
theorem predicate (facts : PredicateFacts ι P U)
    (marker : Bootstrapping.Term V Target) (n : V) :
    U.internalize V ⊢ predicateFormula ι P marker n := by
  suffices all : ∀ n : V, Bootstrapping.Provable U (predicateCode ι P marker.val n) by
    exact tprovable_iff_provable.mpr (by simpa [predicateFormula_val] using all n)
  intro n
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    simpa [predicateFormula_val] using tprovable_iff_provable.mp (predicate_zero facts marker)
  case succ n previous =>
    rcases zero_or_succ n with rfl | ⟨k,rfl⟩
    · simpa [predicateFormula_val] using tprovable_iff_provable.mp (predicate_one facts marker)
    · have previous' : U.internalize V ⊢ predicateFormula ι P marker (k + 1) :=
        tprovable_iff_provable.mpr (by simpa [predicateFormula_val] using previous)
      simpa [predicateFormula_val] using
        tprovable_iff_provable.mp (predicate_succ_positive facts marker (by simp) previous')

theorem exists_zero (facts : ExistenceFacts ι P U)
    (marker : Bootstrapping.Term V Target) :
    U.internalize V ⊢ ∃¹ valueFormula ι marker 0 := by
  have proof := TProof.specialize!
    (by simpa using internal_provable_of_outer_provable (V := V) facts.zero) marker
  simpa [valueFormula,Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,
    SemitermVec.q,Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail] using proof

theorem exists_one (facts : ExistenceFacts ι P U)
    (marker : Bootstrapping.Term V Target) :
    U.internalize V ⊢ ∃¹ valueFormula ι marker 1 := by
  have proof := TProof.specialize!
    (by simpa using internal_provable_of_outer_provable (V := V) facts.one) marker
  simpa [valueFormula,Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,
    SemitermVec.q,Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail] using proof

local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V := V) (L := Target)

theorem exists_succ_positive (predicates : PredicateFacts ι P U)
    (facts : ExistenceFacts ι P U) (marker : Bootstrapping.Term V Target)
    {n : V} (positive : 0 < n)
    (previous : U.internalize V ⊢ ∃¹ valueFormula ι marker n) :
    U.internalize V ⊢ ∃¹ valueFormula ι marker (n + 1) := by
  have one := exists_one facts marker
  unfold valueFormula at previous one ⊢
  rw [numeral_succ_pos' positive]
  refine ?_ ⨀ previous ⨀ one
  apply exs_imp!
  nrm
  apply exs_imp_ctx!
  nrm
  have prior := TProof.shift! (TProof.shift! (predicate predicates marker n))
  simp only [predicateFormula,Bootstrapping.Semiformula.shift_all,
    Bootstrapping.Semiformula.shift_imp,gr_shift] at prior
  have atValue := TProof.specialize! prior (&'1)
  nrm at atValue
  have creation := TProof.specialize₃!
    (by simpa using internal_provable_of_outer_provable (V := V) facts.addOne)
    (&'0) (&'1) marker.shift.shift
  simp [Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,
    SemitermVec.q,Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail] at creation
  have lift : U.internalize V ⊢
      (∃¹ (⌜ι.add⌝ : Bootstrapping.Semiformula V Target 4).subst
        ![cl marker.shift.shift,&'1,&'0,#'0]) 🡒
      (gr ι marker.shift.shift (𝕹 n)).subst ![&'1] 🡒
      (⌜ι.one⌝ : Bootstrapping.Semiformula V Target 2).subst ![marker.shift.shift,&'0] 🡒
      ∃¹ gr ι marker.shift.shift ((𝕹 n : Bootstrapping.Term V ℒₒᵣ) + 𝕹 1) := by
    apply exs_imp!
    nrm
    refine imp_exs_of₃! (&'0) ?_
    nrm
    refine imp_exs₂_of₃! (&'1) (&'2) ?_
    nrm
    cl_prover
  nrm at lift
  cl_prover [atValue,creation,lift]

/-- Every internal numeral has a value, using only guarded operation
existence on the proved predicate. -/
theorem exists_value (predicates : PredicateFacts ι P U)
    (facts : ExistenceFacts ι P U) (marker : Bootstrapping.Term V Target) (n : V) :
    U.internalize V ⊢ ∃¹ valueFormula ι marker n := by
  suffices all : ∀ n : V, Bootstrapping.Provable U (^∃ valueCode ι marker.val n) by
    exact tprovable_iff_provable.mpr (by simpa using all n)
  intro n
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    simpa using tprovable_iff_provable.mp (exists_zero facts marker)
  case succ n previous =>
    rcases zero_or_succ n with rfl | ⟨k,rfl⟩
    · simpa using tprovable_iff_provable.mp (exists_one facts marker)
    · have previous' : U.internalize V ⊢ ∃¹ valueFormula ι marker (k + 1) :=
        tprovable_iff_provable.mpr (by simpa using previous)
      simpa using tprovable_iff_provable.mp
        (exists_succ_positive predicates facts marker (by simp) previous')

end
end OpenTuring.Arithmetic.Interpretation.NumeralPrinter
