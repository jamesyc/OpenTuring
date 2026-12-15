module
public import OpenTuring.Arithmetic.Interpretation.NumeralPrinter

/-! Functionality of closed interpreted numerals with guarded inputs.
The source need only prove functionality on a predicate already established
by the numeral printer. No total-domain interpretation is assumed. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Interpretation.NumeralPrinter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open OpenTuring.FirstOrder.InternalQuantifiers
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open _root_.FFL.FirstOrder.Entailment
open scoped OpenTuring.Arithmetic.Interpretation.ProofTactics

variable {Target : Language} [Target.Encodable] [Target.LORDefinable]

structure FunctionFacts (ι : Interp Target) (P : Semisentence Target 1)
    (U : Theory Target) : Prop where
  zero : U ⊢ “∀ e y z, !ι.zero e y → !ι.zero e z → !ι.eq e y z”
  one : U ⊢ “∀ e y z, !ι.one e y → !ι.one e z → !ι.eq e y z”
  add : U ⊢ “∀ e a b c d y z, !P a → !P b → !P c → !P d →
    !ι.eq e a c → !ι.eq e b d → !ι.add e a b y → !ι.add e c d z → !ι.eq e y z”

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable [OpenTuring.FirstOrder.RelationalLanguage Target V]
variable {ι : Interp Target} {P : Semisentence Target 1}
variable {U : Theory Target} [U.Δ₁]

local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := Target)

omit [OpenTuring.FirstOrder.RelationalLanguage Target V] in
/-- Propositional assembly is proved once on abstract formulas, keeping
the kernel from repeatedly normalizing the interpreted graph definitions. -/
theorem prop_guarded_fun {T : InternalTheory V Target}
    {a₃ a₁ b₂ b₀ p₃ p₂ p₁ p₀ e₃₁ e₂₀ x y e : Bootstrapping.Formula V Target}
    (pfirst : T ⊢ a₃ 🡒 p₃) (psecond : T ⊢ b₂ 🡒 p₂)
    (pthird : T ⊢ a₁ 🡒 p₁) (pfourth : T ⊢ b₀ 🡒 p₀)
    (first : T ⊢ a₃ 🡒 a₁ 🡒 e₃₁) (second : T ⊢ b₂ 🡒 b₀ 🡒 e₂₀)
    (step : T ⊢ p₃ 🡒 p₂ 🡒 p₁ 🡒 p₀ 🡒 e₃₁ 🡒 e₂₀ 🡒 x 🡒 y 🡒 e) :
    T ⊢ ((a₃ ⋏ b₂) ⋏ x) 🡒 ((a₁ ⋏ b₀) ⋏ y) 🡒 e := by
  classical
  apply Entailment.FiniteContext.deduct'
  apply Entailment.FiniteContext.deduct
  have right : [(a₁ ⋏ b₀) ⋏ y,(a₃ ⋏ b₂) ⋏ x] ⊢[T] (a₁ ⋏ b₀) ⋏ y :=
    Entailment.FiniteContext.by_axm₀
  have left : [(a₁ ⋏ b₀) ⋏ y,(a₃ ⋏ b₂) ⋏ x] ⊢[T] (a₃ ⋏ b₂) ⋏ x :=
    Entailment.FiniteContext.by_axm (by simp)
  have ha₃ := Entailment.K_left (Entailment.K_left left)
  have hb₂ := Entailment.K_right (Entailment.K_left left)
  have hx := Entailment.K_right left
  have ha₁ := Entailment.K_left (Entailment.K_left right)
  have hb₀ := Entailment.K_right (Entailment.K_left right)
  have hy := Entailment.K_right right
  have hp₃ := Entailment.FiniteContext.of' pfirst ⨀ ha₃
  have hp₂ := Entailment.FiniteContext.of' psecond ⨀ hb₂
  have hp₁ := Entailment.FiniteContext.of' pthird ⨀ ha₁
  have hp₀ := Entailment.FiniteContext.of' pfourth ⨀ hb₀
  have he₃₁ := Entailment.FiniteContext.of' first ⨀ ha₃ ⨀ ha₁
  have he₂₀ := Entailment.FiniteContext.of' second ⨀ hb₂ ⨀ hb₀
  exact Entailment.FiniteContext.of' step ⨀ hp₃ ⨀ hp₂ ⨀ hp₁ ⨀ hp₀ ⨀ he₃₁ ⨀ he₂₀ ⨀ hx ⨀ hy

theorem functional_zero (facts : FunctionFacts ι P U)
    (marker : Bootstrapping.Term V Target) :
    U.internalize V ⊢ funF ι marker (𝕹 0) := by
  have proof := TProof.specialize!
    (by simpa using internal_provable_of_outer_provable (V := V) facts.zero) marker
  simpa [funF,tEq,Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,
    SemitermVec.q,Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail] using proof

theorem functional_one (facts : FunctionFacts ι P U)
    (marker : Bootstrapping.Term V Target) :
    U.internalize V ⊢ funF ι marker (𝕹 1) := by
  have proof := TProof.specialize!
    (by simpa using internal_provable_of_outer_provable (V := V) facts.one) marker
  simpa [funF,tEq,Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,
    SemitermVec.q,Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail] using proof

theorem functional_succ_positive (predicates : PredicateFacts ι P U)
    (facts : FunctionFacts ι P U) (marker : Bootstrapping.Term V Target)
    {n : V} (positive : 0 < n)
    (previous : U.internalize V ⊢ funF ι marker (𝕹 n)) :
    U.internalize V ⊢ funF ι marker (𝕹 (n + 1)) := by
  have one := functional_one facts marker
  rw [numeral_succ_pos' positive]
  unfold funF
  apply TProof.all₂!
  nrm
  apply exs₂_imp!
  nrm
  apply exs₂_imp_ctx!
  nrm
  have prior := TProof.shift! (TProof.shift! (TProof.shift! (TProof.shift!
    (TProof.shift! (TProof.shift! previous)))))
  have uniqueOne := TProof.shift! (TProof.shift! (TProof.shift! (TProof.shift!
    (TProof.shift! (TProof.shift! one)))))
  simp only [funF_shift] at prior uniqueOne
  unfold funF at prior uniqueOne
  have first := TProof.specialize₂! prior (&'1) (&'3)
  have second := TProof.specialize₂! uniqueOne (&'0) (&'2)
  nrm at first second
  have domainFirst := TProof.specialize!
    (predicate predicates marker.shift.shift.shift.shift.shift.shift n) (&'3)
  have domainSecond := TProof.specialize!
    (predicate predicates marker.shift.shift.shift.shift.shift.shift 1) (&'2)
  have domainThird := TProof.specialize!
    (predicate predicates marker.shift.shift.shift.shift.shift.shift n) (&'1)
  have domainFourth := TProof.specialize!
    (predicate predicates marker.shift.shift.shift.shift.shift.shift 1) (&'0)
  nrm at domainFirst domainSecond domainThird domainFourth
  have step₁ := TProof.specialize!
    (by simpa using internal_provable_of_outer_provable (V := V) facts.add)
    marker.shift.shift.shift.shift.shift.shift
  simp only [Bootstrapping.Semiformula.substs_all] at step₁
  have step₂ := TProof.specialize! step₁ (&'3)
  simp only [Bootstrapping.Semiformula.substs_all] at step₂
  have step := specialize₅! step₂ (&'4) (&'5) (&'0) (&'1) (&'2)
  simp [Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,
    SemitermVec.q,Semiformula.substs_substs,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail] at step
  simp only [Sentence.typed_quote_def] at domainFirst domainSecond domainThird domainFourth first second ⊢
  exact prop_guarded_fun domainFirst domainSecond domainThird domainFourth first second step

/-- A guarded arithmetic graph assigns at most one interpreted value to
each internally coded numeral, up to the supplied equality template. -/
theorem functional (predicates : PredicateFacts ι P U) (facts : FunctionFacts ι P U)
    (marker : Bootstrapping.Term V Target) (n : V) :
    U.internalize V ⊢ funF ι marker (𝕹 n) := by
  suffices all : ∀ n : V, Bootstrapping.Provable U (funC ι marker.val (numeral n)) by
    exact tprovable_iff_provable.mpr (by simpa [funF_val] using all n)
  intro n
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    simpa [funF_val] using tprovable_iff_provable.mp (functional_zero facts marker)
  case succ n previous =>
    rcases zero_or_succ n with rfl | ⟨k,rfl⟩
    · simpa [funF_val] using tprovable_iff_provable.mp (functional_one facts marker)
    · have previous' : U.internalize V ⊢ funF ι marker (𝕹 (k + 1)) :=
        tprovable_iff_provable.mpr (by simpa [funF_val] using previous)
      simpa [funF_val] using tprovable_iff_provable.mp
        (functional_succ_positive predicates facts marker (by simp) previous')

end OpenTuring.Arithmetic.Interpretation.NumeralPrinter
