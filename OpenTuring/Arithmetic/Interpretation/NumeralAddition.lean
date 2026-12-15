module
public import OpenTuring.Arithmetic.Interpretation.NumeralFunctionality
public import OpenTuring.FirstOrder.InternalQuantifierContexts

/-! Uniform addition calculations for guarded interpreted numerals.
The four fixed relational laws are used at actual numeral values. The
induction is on internal proof codes in the ambient arithmetic model. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Interpretation.NumeralPrinter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open OpenTuring.FirstOrder.InternalQuantifiers
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open _root_.FFL.FirstOrder.Entailment
open scoped OpenTuring.Arithmetic.Interpretation.ProofTactics
variable {Target : Language} [Target.Encodable] [Target.LORDefinable]

structure AdditionFacts (ι : Interp Target) (P : Semisentence Target 1)
    (U : Theory Target) : Prop where
  zero : U ⊢ “∀ e a b c, !P a → !P c → !ι.zero e b → !ι.eq e a c → !ι.add e a b c”
  zeroOne : U ⊢ “∀ e a b c, !ι.zero e a → !ι.one e b → !ι.one e c → !ι.add e a b c”
  oneCong : U ⊢ “∀ e a x b o c, !P a → !P x → !ι.one e b → !ι.one e o →
    !ι.eq e a x → !ι.add e x o c → !ι.add e a b c”
  successor : U ⊢ “∀ e a x y b c o p, !P a → !P x → !ι.one e o → !ι.one e p →
    !ι.add e a x y → !ι.add e x o b → !ι.add e y p c → !ι.add e a b c”

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable [OpenTuring.FirstOrder.RelationalLanguage Target V]
variable (ι : Interp Target)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := Target)
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V := V) (L := Target)

noncomputable def additionCode (marker n m : V) : V :=
  ^∀ ^∀ ^∀ imp Target (subst Target (^#2 ∷ 0) (valueCode ι marker n))
    (imp Target (subst Target (^#1 ∷ 0) (valueCode ι marker m))
      (imp Target (subst Target (^#0 ∷ 0) (valueCode ι marker (n+m)))
        (subst Target (marker ∷ ^#2 ∷ ^#1 ∷ ^#0 ∷ 0) (tq ι.add : V))))

instance additionCode_definable : 𝚺ᴬ₁-Function₃ (additionCode ι : V → V → V → V) := by
  unfold additionCode
  definability

noncomputable def additionFormula (marker : Bootstrapping.Term V Target) (n m : V) :
    Bootstrapping.Formula V Target :=
  ∀¹ ∀¹ ∀¹ ((gr ι marker (𝕹 n)).subst ![#'2] 🡒
    (gr ι marker (𝕹 m)).subst ![#'1] 🡒
    (gr ι marker (𝕹 (n+m))).subst ![#'0] 🡒
    (⌜ι.add⌝ : Bootstrapping.Semiformula V Target 4).subst ![cl marker,#'2,#'1,#'0])

theorem additionFormula_val (marker : Bootstrapping.Term V Target) (n m : V) :
    (additionFormula ι marker n m).val = additionCode ι marker.val n m := by
  simp [additionFormula,additionCode,valueCode,tmpl_val]

@[simp] theorem additionFormula_shift (marker : Bootstrapping.Term V Target) (n m : V) :
    (additionFormula ι marker n m).shift = additionFormula ι marker.shift n m := by
  simp [additionFormula,Bootstrapping.Semiformula.shift_substs]

variable {ι} {P : Semisentence Target 1} {U : Theory Target} [U.Δ₁]

omit [OpenTuring.FirstOrder.RelationalLanguage Target V] in
theorem prop_add_zero {T : InternalTheory V Target}
    {A B C PA PC E R : Bootstrapping.Formula V Target}
    (first : T ⊢ A 🡒 PA) (last : T ⊢ C 🡒 PC) (equal : T ⊢ A 🡒 C 🡒 E)
    (law : T ⊢ PA 🡒 PC 🡒 B 🡒 E 🡒 R) : T ⊢ A 🡒 B 🡒 C 🡒 R := by
  classical
  apply Entailment.FiniteContext.deduct'
  apply Entailment.FiniteContext.deduct
  apply Entailment.FiniteContext.deduct
  have a : [C,B,A] ⊢[T] A := Entailment.FiniteContext.by_axm (by simp)
  have b : [C,B,A] ⊢[T] B := Entailment.FiniteContext.by_axm₁
  have c : [C,B,A] ⊢[T] C := Entailment.FiniteContext.by_axm₀
  exact Entailment.FiniteContext.of' law ⨀ (Entailment.FiniteContext.of' first ⨀ a) ⨀
    (Entailment.FiniteContext.of' last ⨀ c) ⨀ b ⨀ (Entailment.FiniteContext.of' equal ⨀ a ⨀ c)

omit [OpenTuring.FirstOrder.RelationalLanguage Target V] in
theorem prop_add_one {T : InternalTheory V Target}
    {A B X O D PA PX E R : Bootstrapping.Formula V Target}
    (first : T ⊢ A 🡒 PA) (second : T ⊢ X 🡒 PX) (equal : T ⊢ A 🡒 X 🡒 E)
    (law : T ⊢ PA 🡒 PX 🡒 B 🡒 O 🡒 E 🡒 D 🡒 R) :
    T ⊢ A 🡒 B 🡒 ((X ⋏ O) ⋏ D) 🡒 R := by
  classical
  apply Entailment.FiniteContext.deduct'
  apply Entailment.FiniteContext.deduct
  apply Entailment.FiniteContext.deduct
  have a : [(X ⋏ O) ⋏ D,B,A] ⊢[T] A := Entailment.FiniteContext.by_axm (by simp)
  have b : [(X ⋏ O) ⋏ D,B,A] ⊢[T] B := Entailment.FiniteContext.by_axm₁
  have triple : [(X ⋏ O) ⋏ D,B,A] ⊢[T] (X ⋏ O) ⋏ D := Entailment.FiniteContext.by_axm₀
  have x := Entailment.K_left (Entailment.K_left triple)
  have o := Entailment.K_right (Entailment.K_left triple)
  have d := Entailment.K_right triple
  exact Entailment.FiniteContext.of' law ⨀ (Entailment.FiniteContext.of' first ⨀ a) ⨀
    (Entailment.FiniteContext.of' second ⨀ x) ⨀ b ⨀ o ⨀
    (Entailment.FiniteContext.of' equal ⨀ a ⨀ x) ⨀ d

omit [OpenTuring.FirstOrder.RelationalLanguage Target V] in
theorem prop_add_successor {T : InternalTheory V Target}
    {A X O D Y P E PA PX C R : Bootstrapping.Formula V Target}
    (calculated : T ⊢ A 🡒 X 🡒 Y 🡒 C) (first : T ⊢ A 🡒 PA) (second : T ⊢ X 🡒 PX)
    (law : T ⊢ PA 🡒 PX 🡒 O 🡒 P 🡒 C 🡒 D 🡒 E 🡒 R) :
    T ⊢ A 🡒 ((X ⋏ O) ⋏ D) 🡒 ((Y ⋏ P) ⋏ E) 🡒 R := by
  classical
  apply Entailment.FiniteContext.deduct'
  apply Entailment.FiniteContext.deduct
  apply Entailment.FiniteContext.deduct
  have a : [(Y ⋏ P) ⋏ E,(X ⋏ O) ⋏ D,A] ⊢[T] A := Entailment.FiniteContext.by_axm (by simp)
  have lower : [(Y ⋏ P) ⋏ E,(X ⋏ O) ⋏ D,A] ⊢[T] (X ⋏ O) ⋏ D := Entailment.FiniteContext.by_axm₁
  have upper : [(Y ⋏ P) ⋏ E,(X ⋏ O) ⋏ D,A] ⊢[T] (Y ⋏ P) ⋏ E := Entailment.FiniteContext.by_axm₀
  have x := Entailment.K_left (Entailment.K_left lower)
  have o := Entailment.K_right (Entailment.K_left lower)
  have d := Entailment.K_right lower
  have y := Entailment.K_left (Entailment.K_left upper)
  have p := Entailment.K_right (Entailment.K_left upper)
  have e := Entailment.K_right upper
  exact Entailment.FiniteContext.of' law ⨀ (Entailment.FiniteContext.of' first ⨀ a) ⨀
    (Entailment.FiniteContext.of' second ⨀ x) ⨀ o ⨀ p ⨀
    (Entailment.FiniteContext.of' calculated ⨀ a ⨀ x ⨀ y) ⨀ d ⨀ e

theorem addition_zero (predicates : PredicateFacts ι P U) (functions : FunctionFacts ι P U)
    (facts : AdditionFacts ι P U) (marker : Bootstrapping.Term V Target) (n : V) :
    U.internalize V ⊢ additionFormula ι marker n 0 := by
  unfold additionFormula
  simp only [add_zero]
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
    (by simpa using internal_provable_of_outer_provable (V := V) facts.zero)
    (&'0) (&'1) (&'2) marker.shift.shift.shift
  nrm at first last equal
  simp [Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail] at law
  simp only [Sentence.typed_quote_def] at first last equal ⊢
  exact prop_add_zero first last equal law

theorem addition_zero_one (facts : AdditionFacts ι P U)
    (marker : Bootstrapping.Term V Target) :
    U.internalize V ⊢ additionFormula ι marker 0 1 := by
  unfold additionFormula
  simp only [zero_add]
  apply TProof.all!
  nrm
  apply TProof.all₂!
  nrm
  have law := TProof.specialize₄!
    (by simpa using internal_provable_of_outer_provable (V := V) facts.zeroOne)
    (&'0) (&'1) (&'2) marker.shift.shift.shift
  simpa [Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail] using law

theorem addition_one_positive (predicates : PredicateFacts ι P U)
    (functions : FunctionFacts ι P U) (facts : AdditionFacts ι P U)
    (marker : Bootstrapping.Term V Target) {n : V} (positive : 0 < n) :
    U.internalize V ⊢ additionFormula ι marker n 1 := by
  unfold additionFormula
  rw [numeral_succ_pos' positive]
  apply TProof.all!
  nrm
  apply TProof.all₂!
  nrm
  apply exs₂_imp_ctx₂!
  nrm
  have first := TProof.specialize!
    (predicate predicates marker.shift.shift.shift.shift.shift n) (&'4)
  have second := TProof.specialize!
    (predicate predicates marker.shift.shift.shift.shift.shift n) (&'1)
  have equal := TProof.specialize₂!
    (functional predicates functions marker.shift.shift.shift.shift.shift n) (&'1) (&'4)
  nrm at first second equal
  have law₁ := TProof.specialize!
    (by simpa using internal_provable_of_outer_provable (V := V) facts.oneCong)
    marker.shift.shift.shift.shift.shift
  simp only [Bootstrapping.Semiformula.substs_all] at law₁
  have law₂ := TProof.specialize! law₁ (&'4)
  simp only [Bootstrapping.Semiformula.substs_all] at law₂
  have law := TProof.specialize₄! law₂ (&'2) (&'0) (&'3) (&'1)
  simp [Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,
    SemitermVec.q,Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail] at law
  simp only [Sentence.typed_quote_def] at first second equal ⊢
  exact prop_add_one first second equal law

theorem addition_successor (predicates : PredicateFacts ι P U)
    (facts : AdditionFacts ι P U) (marker : Bootstrapping.Term V Target)
    (n : V) {m : V} (positive : 0 < m)
    (previous : U.internalize V ⊢ additionFormula ι marker n m) :
    U.internalize V ⊢ additionFormula ι marker n (m + 1) := by
  have sumPositive : 0 < n + m := lt_of_lt_of_le positive (le_add_of_nonneg_left (by simp))
  unfold additionFormula
  rw [← add_assoc,numeral_succ_pos' positive,numeral_succ_pos' sumPositive]
  apply TProof.all!
  nrm
  apply TProof.all₂!
  nrm
  apply exs₂_imp_ctx!
  nrm
  apply exs₂_imp_ctx₂!
  nrm
  have prior := TProof.shift! (TProof.shift! (TProof.shift! (TProof.shift!
    (TProof.shift! (TProof.shift! (TProof.shift! previous))))))
  simp only [additionFormula_shift] at prior
  have calculated := TProof.specialize₃! prior (&'1) (&'3) (&'6)
  have first := TProof.specialize!
    (predicate predicates marker.shift.shift.shift.shift.shift.shift.shift n) (&'6)
  have second := TProof.specialize!
    (predicate predicates marker.shift.shift.shift.shift.shift.shift.shift m) (&'3)
  nrm at calculated first second
  have law₁ := TProof.specialize₄!
    (by simpa using internal_provable_of_outer_provable (V := V) facts.successor)
    (&'1) (&'3) (&'6) marker.shift.shift.shift.shift.shift.shift.shift
  simp only [Bootstrapping.Semiformula.substs_all] at law₁
  have law := TProof.specialize₄! law₁ (&'0) (&'2) (&'4) (&'5)
  simp [Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,
    SemitermVec.q,Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail] at law
  simp only [Sentence.typed_quote_def] at calculated first second ⊢
  exact prop_add_successor calculated first second law

/-- Addition of any two ambient-model indices is certified by an actual
source proof about their interpreted numeral values. -/
theorem addition (predicates : PredicateFacts ι P U) (functions : FunctionFacts ι P U)
    (facts : AdditionFacts ι P U) (marker : Bootstrapping.Term V Target) (n m : V) :
    U.internalize V ⊢ additionFormula ι marker n m := by
  suffices all : ∀ m : V, Bootstrapping.Provable U (additionCode ι marker.val n m) by
    exact tprovable_iff_provable.mpr (by simpa [additionFormula_val] using all m)
  intro m
  induction m using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    simpa [additionFormula_val] using
      tprovable_iff_provable.mp (addition_zero predicates functions facts marker n)
  case succ m previous =>
    rcases zero_or_succ m with rfl | ⟨k,rfl⟩
    · rcases zero_or_succ n with rfl | ⟨j,rfl⟩
      · simpa [additionFormula_val] using
          tprovable_iff_provable.mp (addition_zero_one facts marker)
      · simpa [additionFormula_val] using
          tprovable_iff_provable.mp (addition_one_positive predicates functions facts marker (by simp))
    · have previous' : U.internalize V ⊢ additionFormula ι marker n (k+1) :=
        tprovable_iff_provable.mpr (by simpa [additionFormula_val] using previous)
      simpa [additionFormula_val] using tprovable_iff_provable.mp
        (addition_successor predicates facts marker n (by simp) previous')

end OpenTuring.Arithmetic.Interpretation.NumeralPrinter
