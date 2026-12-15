module
public import OpenTuring.FirstOrder.InternalTermEvaluation.Quotes
public import OpenTuring.Theory.NF.FiniteAxioms.Coding
public import OpenTuring.Theory.NF.FiniteAxioms.NumericalSyntax

/-! # Internal numerical evaluation of the finite NF signature

Foundation syntax codes are evaluated into the polynomial term numbers used
by finite satisfaction. Bound variables read an internal vector; all free
parameters receive zero. The generic term recursor supplies this operation
for every internally well-formed term, including nonstandard terms.
-/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.LocalTerms
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open OpenTuring.FirstOrder.InternalTermEvaluation
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

local instance (arity : Nat) : GödelQuote (FunctionSymbol arity) V :=
  Bootstrapping.gödelQuoteFunc (L := language) arity

theorem isFunc_iff (arity symbol : V) :
    language.IsFunc arity symbol ↔
      (arity = 0 ∧ symbol = 0) ∨ (arity = 2 ∧ symbol < 32) := by
  change V ⊧/![arity,symbol] functionRecognition.formula.val ↔ _
  simp [functionRecognition,numeral_eq_natCast]

theorem encode_zero : Encodable.encode FunctionSymbol.zero = 0 := rfl

theorem encode_binary (tag : Fin 32) : Encodable.encode (FunctionSymbol.binary tag) = tag.val := by
  change (functions 2).idxOf (.binary tag) = tag.val
  have within : tag.val < (functions 2).length := by simp [functions]
  simpa [functions] using (functions_distinct 2).idxOf_getElem tag.val within

@[simp] theorem quote_zero : (⌜(FunctionSymbol.zero : language.Func 0)⌝ : V) = 0 := by
  rw [Bootstrapping.quote_func_def (L := language)]
  rfl

@[simp] theorem quote_binary (tag : Fin 32) :
    (⌜(FunctionSymbol.binary tag : language.Func 2)⌝ : V) = (tag.val : V) := by
  rw [Bootstrapping.quote_func_def (L := language)]
  exact congrArg (Nat.cast : Nat → V) (encode_binary tag)

/-- The arity-zero branch is the sole constant. Every valid nonconstant
symbol has arity two; the other inputs simply complete the arithmetic
operation to a total function. -/
noncomputable def operation (arity symbol values : V) : V := by
  classical
  exact if arity = 0 then 0 else
    Numerical.pairValue symbol (Numerical.pairValue values.[0] values.[1]) + 1

def operationGraphFrom (lookup : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 4 :=
  .mkSigma “y k f vs.
    (k = 0 ∧ y = 0) ∨
    (k ≠ 0 ∧ ∃ x z, !lookup x vs 0 ∧ !lookup z vs 1 ∧
      y = (f + ((x+z)*(x+z)+x))*(f + ((x+z)*(x+z)+x))+f+1)”

private theorem operation_defined_from (lookupGraph : 𝚺ᴬ₁.Semisentence 3)
    (lookup : V → V → V) (defined : 𝚺ᴬ₁-Function₂ lookup via lookupGraph) :
    𝚺ᴬ₁-Function₃ (fun arity symbol values : V =>
      if arity = 0 then 0 else Numerical.pairValue symbol
        (Numerical.pairValue (lookup values 0) (lookup values 1)) + 1)
      via operationGraphFrom lookupGraph := by
  classical
  refine .mk fun v => ?_
  simp [operationGraphFrom,defined.iff,Numerical.pairValue]
  split_ifs <;> simp_all

def operationGraph : 𝚺ᴬ₁.Semisentence 4 := operationGraphFrom nthDef

theorem operation_defined : 𝚺ᴬ₁-Function₃ (operation : V → V → V → V) via operationGraph :=
  operation_defined_from nthDef nth nth_defined

noncomputable def algebra : Algebra V where
  operation := operation
  graph := operationGraph
  defined := operation_defined

@[simp] theorem operation_zero (symbol values : V) : operation 0 symbol values = 0 := by
  simp [operation]

theorem operation_two (symbol values : V) : operation 2 symbol values =
    Numerical.pairValue symbol (Numerical.pairValue values.[0] values.[1]) + 1 := by
  simp [operation]

theorem compatible (truth : V → Prop) :
    (algebra : Algebra V).Compatible (structureOf (Numerical.signature truth)) := by
  intro k symbol values
  cases symbol with
  | zero =>
    change operation 0 _ _ = (0 : V)
    exact operation_zero _ _
  | binary tag =>
    change operation (2 : V) ⌜(FunctionSymbol.binary tag : language.Func 2)⌝
      (matrixToVec values) = Numerical.binaryValue tag (values 0) (values 1)
    rw [operation_two,quote_binary]
    simp [Numerical.binaryValue,numeral_eq_natCast,Matrix.vecHead,Matrix.vecTail]

noncomputable def term (bounds code : V) : V :=
  (algebra : Algebra V).eval language bounds 0 code

noncomputable def terms (count bounds codes : V) : V :=
  (algebra : Algebra V).evalVec language count bounds 0 codes

/-- The graph is fixed syntax, independent of the arithmetic carrier. -/
noncomputable def termGraph : 𝚺ᴬ₁.Semisentence 3 :=
  ((Algebra.blueprint operationGraph).result language).rew
    (Rew.subst ![#0,#2,#1,Numerical.zeroTerm])

noncomputable def termsGraph : 𝚺ᴬ₁.Semisentence 4 :=
  ((Algebra.blueprint operationGraph).resultVec language).rew
    (Rew.subst ![#0,#1,#3,#2,Numerical.zeroTerm])

instance term_defined : 𝚺ᴬ₁-Function₂ (term : V → V → V) via termGraph :=
  .mk fun v => by
    simpa [termGraph,term,Algebra.eval,algebra,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
      Function.comp_def] using
      ((algebra : Algebra V).construction.result_defined (L := language)).defined ![v 0,v 2,v 1,0]

instance term_definable : 𝚺ᴬ₁-Function₂ (term : V → V → V) := term_defined.to_definable

instance term_definable' (Γ n) : Γᴬ_[n+1]-Function₂ (term : V → V → V) :=
  term_definable.of_sigmaOne

instance terms_defined : 𝚺ᴬ₁-Function₃ (terms : V → V → V → V) via termsGraph :=
  .mk fun v => by
    simpa [termsGraph,terms,Algebra.evalVec,algebra,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
      Function.comp_def] using
      ((algebra : Algebra V).construction.resultVec_defined (L := language)).defined
        ![v 0,v 1,v 3,v 2,0]

instance terms_definable : 𝚺ᴬ₁-Function₃ (terms : V → V → V → V) := terms_defined.to_definable

instance terms_definable' (Γ n) : Γᴬ_[n+1]-Function₃ (terms : V → V → V → V) :=
  terms_definable.of_sigmaOne

@[simp] theorem term_bvar (bounds i : V) : term bounds ^#i = bounds.[i] :=
  algebra.eval_bvar bounds 0 i

@[simp] theorem term_fvar (bounds i : V) : term bounds ^&i = 0 :=
  algebra.eval_fvar bounds 0 i

@[simp] theorem term_zero (bounds : V) : term bounds (^func 0 0 0) = 0 := by
  have function : language.IsFunc (0 : V) 0 := (isFunc_iff _ _).mpr (Or.inl ⟨rfl,rfl⟩)
  rw [term,algebra.eval_func _ _ function (IsUTermVec.empty (L := language))]
  exact operation_zero _ _

theorem term_binary (bounds : V) {symbol left right : V} (symbol_lt : symbol < 32)
    (left_formed : IsUTerm language left) (right_formed : IsUTerm language right) :
    term bounds (^func 2 symbol (left ∷ right ∷ 0)) =
      Numerical.pairValue symbol (Numerical.pairValue (term bounds left) (term bounds right)) + 1 := by
  have function : language.IsFunc (2 : V) symbol := (isFunc_iff _ _).mpr (Or.inr ⟨rfl,symbol_lt⟩)
  have formed : IsUTermVec language (2 : V) (left ∷ right ∷ 0) := by
    exact IsUTermVec.mkSeq₂_iff.mpr ⟨left_formed,right_formed⟩
  rw [term,algebra.eval_func _ _ function formed]
  change operation (2 : V) symbol _ = _
  rw [operation_two]
  rw [algebra.nth_evalVec formed (by simp : (0 : V) < 2),
    algebra.nth_evalVec formed (by simp : (1 : V) < 2)]
  simp only [nth_adjoin_zero,nth_adjoin_one]
  rfl

theorem term_shift (bounds : V) {code : V} (formed : IsUTerm language code) :
    term bounds (termShift language code) = term bounds code :=
  algebra.eval_shift bounds 0 formed

theorem term_bShift (head bounds : V) {code : V} (formed : IsUTerm language code) :
    term (head ∷ bounds) (termBShift language code) = term bounds code :=
  algebra.eval_bShift head bounds 0 formed

theorem term_subst (bounds : V) {scope target replacement code : V}
    (formed : IsSemiterm language scope code)
    (substitution : IsSemitermVec language scope target replacement) :
    term bounds (termSubst language replacement code) = term (terms scope bounds replacement) code :=
  algebra.eval_subst bounds 0 formed substitution

theorem terms_subst (bounds : V) {count scope target replacement codes : V}
    (formed : IsSemitermVec language count scope codes)
    (substitution : IsSemitermVec language scope target replacement) :
    terms count bounds (termSubstVec language count replacement codes) =
      terms count (terms scope bounds replacement) codes :=
  algebra.evalVec_subst bounds 0 formed substitution

theorem term_quote {n : Nat} (t : SyntacticSemiterm language n) (bounds : Fin n → V) :
    term (matrixToVec bounds) (⌜t⌝ : V) =
      (Numerical.terms.translate t).val bounds (fun _ => 0) := by
  rw [Numerical.term_value (fun _ : V => False)]
  exact algebra.eval_quote _ (compatible (fun _ => False)) t bounds 0

theorem term_quote_closed {n : Nat} (t : ClosedSemiterm language n) (bounds : Fin n → V) :
    term (matrixToVec bounds) (⌜t⌝ : V) =
      (Numerical.terms.translate t).val bounds Empty.elim := by
  rw [Numerical.term_value (fun _ : V => False)]
  exact algebra.eval_quote_closed _ (compatible (fun _ => False)) t bounds 0

end OpenTuring.Theory.NF.FiniteAxioms.LocalTerms
