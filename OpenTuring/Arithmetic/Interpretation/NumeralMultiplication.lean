module
public import OpenTuring.Arithmetic.Interpretation.NumeralAddition

/-! Uniform multiplication calculations for guarded interpreted numerals.
The proof uses the already established addition printer and existential
numeral values. No source induction schema is used. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Interpretation.NumeralPrinter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open OpenTuring.FirstOrder.InternalQuantifiers
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open _root_.FFL.FirstOrder.Entailment
open scoped OpenTuring.Arithmetic.Interpretation.ProofTactics
variable {Target : Language} [Target.Encodable] [Target.LORDefinable]

structure MultiplicationFacts (ι : Interp Target) (P : Semisentence Target 1)
    (U : Theory Target) : Prop where
  zero : U ⊢ “∀ e a b c, !P a → !ι.zero e b → !ι.zero e c → !ι.mul e a b c”
  one : U ⊢ “∀ e a b c, !P a → !P c → !ι.one e b → !ι.eq e a c → !ι.mul e a b c”
  successor : U ⊢ “∀ e a x y b c o, !P a → !P x → !ι.one e o →
    !ι.add e x o b → !ι.mul e a x y → !ι.add e y a c → !ι.mul e a b c”

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable [OpenTuring.FirstOrder.RelationalLanguage Target V]
variable (ι : Interp Target)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := Target)
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V := V) (L := Target)

noncomputable def multiplicationCode (marker n m : V) : V :=
  ^∀ ^∀ ^∀ imp Target (subst Target (^#2 ∷ 0) (valueCode ι marker n))
    (imp Target (subst Target (^#1 ∷ 0) (valueCode ι marker m))
      (imp Target (subst Target (^#0 ∷ 0) (valueCode ι marker (n*m)))
        (subst Target (marker ∷ ^#2 ∷ ^#1 ∷ ^#0 ∷ 0) (tq ι.mul : V))))

instance multiplicationCode_definable :
    𝚺ᴬ₁-Function₃ (multiplicationCode ι : V → V → V → V) := by
  unfold multiplicationCode
  definability

noncomputable def multiplicationFormula (marker : Bootstrapping.Term V Target) (n m : V) :
    Bootstrapping.Formula V Target :=
  ∀¹ ∀¹ ∀¹ ((gr ι marker (𝕹 n)).subst ![#'2] 🡒
    (gr ι marker (𝕹 m)).subst ![#'1] 🡒
    (gr ι marker (𝕹 (n*m))).subst ![#'0] 🡒
    (⌜ι.mul⌝ : Bootstrapping.Semiformula V Target 4).subst ![cl marker,#'2,#'1,#'0])

theorem multiplicationFormula_val (marker : Bootstrapping.Term V Target) (n m : V) :
    (multiplicationFormula ι marker n m).val = multiplicationCode ι marker.val n m := by
  simp [multiplicationFormula,multiplicationCode,valueCode,tmpl_val]

@[simp] theorem multiplicationFormula_shift (marker : Bootstrapping.Term V Target) (n m : V) :
    (multiplicationFormula ι marker n m).shift = multiplicationFormula ι marker.shift n m := by
  simp [multiplicationFormula,Bootstrapping.Semiformula.shift_substs]

variable {ι} {P : Semisentence Target 1} {U : Theory Target} [U.Δ₁]

omit [OpenTuring.FirstOrder.RelationalLanguage Target V] in
theorem prop_mul_successor {T : InternalTheory V Target}
    {Y A X O D C PA PX M S R : Bootstrapping.Formula V Target}
    (product : T ⊢ A 🡒 X 🡒 Y 🡒 M) (sum : T ⊢ Y 🡒 A 🡒 C 🡒 S)
    (first : T ⊢ A 🡒 PA) (second : T ⊢ X 🡒 PX)
    (law : T ⊢ PA 🡒 PX 🡒 O 🡒 D 🡒 M 🡒 S 🡒 R) :
    T ⊢ Y 🡒 A 🡒 ((X ⋏ O) ⋏ D) 🡒 C 🡒 R := by
  classical
  apply Entailment.FiniteContext.deduct'
  apply Entailment.FiniteContext.deduct
  apply Entailment.FiniteContext.deduct
  apply Entailment.FiniteContext.deduct
  have y : [C,(X ⋏ O) ⋏ D,A,Y] ⊢[T] Y := Entailment.FiniteContext.by_axm (by simp)
  have a : [C,(X ⋏ O) ⋏ D,A,Y] ⊢[T] A := Entailment.FiniteContext.by_axm (by simp)
  have c : [C,(X ⋏ O) ⋏ D,A,Y] ⊢[T] C := Entailment.FiniteContext.by_axm₀
  have triple : [C,(X ⋏ O) ⋏ D,A,Y] ⊢[T] (X ⋏ O) ⋏ D := Entailment.FiniteContext.by_axm₁
  have x := Entailment.K_left (Entailment.K_left triple)
  have o := Entailment.K_right (Entailment.K_left triple)
  have d := Entailment.K_right triple
  exact Entailment.FiniteContext.of' law ⨀ (Entailment.FiniteContext.of' first ⨀ a) ⨀
    (Entailment.FiniteContext.of' second ⨀ x) ⨀ o ⨀ d ⨀
    (Entailment.FiniteContext.of' product ⨀ a ⨀ x ⨀ y) ⨀
    (Entailment.FiniteContext.of' sum ⨀ y ⨀ a ⨀ c)

theorem multiplication_zero (predicates : PredicateFacts ι P U)
    (facts : MultiplicationFacts ι P U) (marker : Bootstrapping.Term V Target) (n : V) :
    U.internalize V ⊢ multiplicationFormula ι marker n 0 := by
  unfold multiplicationFormula
  simp only [mul_zero]
  apply TProof.all!
  nrm
  apply TProof.all₂!
  nrm
  have first := TProof.specialize!
    (predicate predicates marker.shift.shift.shift n) (&'2)
  have law := TProof.specialize₄!
    (by simpa using internal_provable_of_outer_provable (V := V) facts.zero)
    (&'0) (&'1) (&'2) marker.shift.shift.shift
  nrm at first
  simp [Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail] at law
  simp only [Sentence.typed_quote_def] at first ⊢
  exact Entailment.C_trans first law

theorem multiplication_one (predicates : PredicateFacts ι P U)
    (functions : FunctionFacts ι P U) (facts : MultiplicationFacts ι P U)
    (marker : Bootstrapping.Term V Target) (n : V) :
    U.internalize V ⊢ multiplicationFormula ι marker n 1 := by
  unfold multiplicationFormula
  simp only [mul_one]
  apply TProof.all!
  nrm
  apply TProof.all₂!
  nrm
  have first := TProof.specialize!
    (predicate predicates marker.shift.shift.shift n) (&'2)
  have last := TProof.specialize!
    (predicate predicates marker.shift.shift.shift n) (&'0)
  have equal := TProof.specialize₂!
    (functional predicates functions marker.shift.shift.shift n) (&'0) (&'2)
  have law := TProof.specialize₄!
    (by simpa using internal_provable_of_outer_provable (V := V) facts.one)
    (&'0) (&'1) (&'2) marker.shift.shift.shift
  nrm at first last equal
  simp [Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail] at law
  simp only [Sentence.typed_quote_def] at first last equal ⊢
  exact prop_add_zero first last equal law

theorem multiplication_successor (predicates : PredicateFacts ι P U)
    (existence : ExistenceFacts ι P U) (functions : FunctionFacts ι P U)
    (additionFacts : AdditionFacts ι P U) (facts : MultiplicationFacts ι P U)
    (marker : Bootstrapping.Term V Target) (n : V) {m : V} (positive : 0 < m)
    (previous : U.internalize V ⊢ multiplicationFormula ι marker n m) :
    U.internalize V ⊢ multiplicationFormula ι marker n (m + 1) := by
  unfold multiplicationFormula
  rw [mul_add,mul_one,numeral_succ_pos' positive]
  apply TProof.all!
  nrm
  apply TProof.all₂!
  nrm
  apply exs₂_imp_ctx!
  nrm
  refine ?_ ⨀ exists_value predicates existence marker.shift.shift.shift.shift.shift (n*m)
  unfold valueFormula
  apply exs_imp!
  nrm
  have prior := TProof.shift! (TProof.shift! (TProof.shift! (TProof.shift!
    (TProof.shift! (TProof.shift! previous)))))
  simp only [multiplicationFormula_shift] at prior
  have product := TProof.specialize₃! prior (&'0) (&'2) (&'5)
  have sum := TProof.specialize₃!
    (addition predicates functions additionFacts marker.shift.shift.shift.shift.shift.shift (n*m) n)
    (&'3) (&'5) (&'0)
  have first := TProof.specialize!
    (predicate predicates marker.shift.shift.shift.shift.shift.shift n) (&'5)
  have second := TProof.specialize!
    (predicate predicates marker.shift.shift.shift.shift.shift.shift m) (&'2)
  nrm at product sum first second
  have law₁ := TProof.specialize!
    (by simpa using internal_provable_of_outer_provable (V := V) facts.successor)
    marker.shift.shift.shift.shift.shift.shift
  simp only [Bootstrapping.Semiformula.substs_all] at law₁
  have law₂ := TProof.specialize! law₁ (&'5)
  simp only [Bootstrapping.Semiformula.substs_all] at law₂
  have law := specialize₅! law₂ (&'1) (&'3) (&'4) (&'0) (&'2)
  simp [Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,
    SemitermVec.q,Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail] at law
  simp only [Sentence.typed_quote_def] at product sum first second ⊢
  exact prop_mul_successor product sum first second law

theorem multiplication (predicates : PredicateFacts ι P U)
    (existence : ExistenceFacts ι P U) (functions : FunctionFacts ι P U)
    (additionFacts : AdditionFacts ι P U) (facts : MultiplicationFacts ι P U)
    (marker : Bootstrapping.Term V Target) (n m : V) :
    U.internalize V ⊢ multiplicationFormula ι marker n m := by
  suffices all : ∀ m : V, Bootstrapping.Provable U (multiplicationCode ι marker.val n m) by
    exact tprovable_iff_provable.mpr (by simpa [multiplicationFormula_val] using all m)
  intro m
  induction m using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    simpa [multiplicationFormula_val] using
      tprovable_iff_provable.mp (multiplication_zero predicates facts marker n)
  case succ m previous =>
    rcases zero_or_succ m with rfl | ⟨k,rfl⟩
    · simpa [multiplicationFormula_val] using
        tprovable_iff_provable.mp (multiplication_one predicates functions facts marker n)
    · have previous' : U.internalize V ⊢ multiplicationFormula ι marker n (k+1) :=
        tprovable_iff_provable.mpr (by simpa [multiplicationFormula_val] using previous)
      simpa [multiplicationFormula_val] using tprovable_iff_provable.mp
        (multiplication_successor predicates existence functions additionFacts facts marker n
          (by simp) previous')

end OpenTuring.Arithmetic.Interpretation.NumeralPrinter
