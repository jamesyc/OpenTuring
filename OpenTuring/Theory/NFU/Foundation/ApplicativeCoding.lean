module
public import OpenTuring.Theory.NFU.Foundation.ApplicativeSyntax
public import OpenTuring.Theory.NFU.Foundation.Relational
public import OpenTuring.Calculus.Applicative.FirstOrder.Coding
public import OpenTuring.FirstOrder.InternalFormulaInterpretation.Quotes
public import OpenTuring.Arithmetic.Interpretation.CodedRelational

/-! The three literal Boolean-membership templates form an effective internal
interpretation of the NFU source signature. Quotation and formula recursion
use the generic relational interpretation, without internal proof transport. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation.Applicative

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.InternalFormulaInterpretation

local notation "Target" => Calculus.Applicative.FirstOrder.language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

local instance (arity : Nat) : GödelQuote (RelationSymbol arity) V :=
  Bootstrapping.gödelQuoteRel (L := language) arity

theorem isRel_iff (arity symbol : V) : language.IsRel arity symbol ↔
    (arity = 1 ∧ symbol = 0) ∨ (arity = 2 ∧ (symbol = 0 ∨ symbol = 1)) := by
  change V ⊧/![arity,symbol] relationRecognition.formula.val ↔ _
  simp [relationRecognition,lt_two_iff_le_one,le_one_iff_eq_zero_or_one]

@[simp] theorem quote_set : (⌜(RelationSymbol.set : language.Rel 1)⌝ : V) = 0 := rfl
@[simp] theorem quote_equal : (⌜(RelationSymbol.equal : language.Rel 2)⌝ : V) = 0 := rfl
@[simp] theorem quote_member : (⌜(RelationSymbol.member : language.Rel 2)⌝ : V) = 1 := by
  rw [Bootstrapping.quote_rel_def (L := language)]
  change ((1 : Nat) : V) = 1
  simp

noncomputable def selectedCode (setCode equalCode memberCode : Nat) (arity symbol : V) : V := by
  classical
  exact if arity = 1 then (setCode : V) else if symbol = 0 then (equalCode : V) else (memberCode : V)

def selectorGraph (setCode equalCode memberCode : Nat) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “out arity symbol. (arity = 1 ∧ out = ↑setCode) ∨
    (arity ≠ 1 ∧ ((symbol = 0 ∧ out = ↑equalCode) ∨ (symbol ≠ 0 ∧ out = ↑memberCode)))”

theorem selected_defined (setCode equalCode memberCode : Nat) :
    𝚺ᴬ₁-Function₂ (selectedCode setCode equalCode memberCode : V → V → V)
      via selectorGraph setCode equalCode memberCode := by
  classical
  refine .mk fun v => ?_
  simp [selectorGraph,selectedCode,numeral_eq_natCast]
  split_ifs <;> simp_all

@[irreducible] noncomputable def setIndex : Nat := OpenTuring.Arithmetic.Interpretation.tq setBody
@[irreducible] noncomputable def equalIndex : Nat :=
  OpenTuring.Arithmetic.Interpretation.tq (interpretation.relation RelationSymbol.equal)
@[irreducible] noncomputable def memberIndex : Nat := OpenTuring.Arithmetic.Interpretation.tq memberBody

noncomputable def templateCode : V → V → V :=
  selectedCode setIndex equalIndex memberIndex

noncomputable def templateGraph : 𝚺ᴬ₁.Semisentence 3 :=
  selectorGraph setIndex equalIndex memberIndex

instance template_defined : 𝚺ᴬ₁-Function₂ (templateCode : V → V → V) via templateGraph :=
  selected_defined setIndex equalIndex memberIndex

@[simp] theorem templateCode_set (symbol : V) : templateCode 1 symbol = (⌜setBody⌝ : V) := by
  simp only [templateCode,selectedCode]
  unfold setIndex
  exact OpenTuring.Arithmetic.Interpretation.tq_eq setBody

@[simp] theorem templateCode_equal : templateCode (2 : V) 0 =
    (⌜interpretation.relation RelationSymbol.equal⌝ : V) := by
  simp only [templateCode,selectedCode,show (2 : V) ≠ 1 by simp,ite_false]
  unfold equalIndex
  exact OpenTuring.Arithmetic.Interpretation.tq_eq _

@[simp] theorem templateCode_member : templateCode (2 : V) 1 = (⌜memberBody⌝ : V) := by
  simp only [templateCode,selectedCode,show (2 : V) ≠ 1 by simp,ite_false,
    show (1 : V) ≠ 0 by simp]
  unfold memberIndex
  exact OpenTuring.Arithmetic.Interpretation.tq_eq memberBody

noncomputable def templates : Templates language Target V where
  code := templateCode
  graph := templateGraph
  defined := template_defined
  formed := by
    intro arity symbol recognized
    rcases (isRel_iff arity symbol).mp recognized with ⟨rfl,rfl⟩ | ⟨rfl,rfl | rfl⟩
    · rw [templateCode_set]
      exact Sentence.quote_isSemiformul₁ setBody
    · rw [templateCode_equal]
      exact Sentence.quote_isSemiformula (interpretation.relation RelationSymbol.equal)
    · rw [templateCode_member]
      exact Sentence.quote_isSemiformula memberBody
  closed := by
    intro arity symbol recognized
    rcases (isRel_iff arity symbol).mp recognized with ⟨rfl,rfl⟩ | ⟨rfl,rfl | rfl⟩
    · rw [templateCode_set]
      exact quote_closed_shift setBody
    · rw [templateCode_equal]
      exact quote_closed_shift (interpretation.relation RelationSymbol.equal)
    · rw [templateCode_member]
      exact quote_closed_shift memberBody

theorem templates_quotes : (templates : Templates language Target V).Quotes interpretation := by
  intro arity symbol
  cases symbol with
  | equal => simpa only [templates,Nat.cast_ofNat,quote_equal] using templateCode_equal (V := V)
  | member => simpa only [templates,Nat.cast_ofNat,quote_member,interpretation] using templateCode_member (V := V)
  | set => simpa only [templates,Nat.cast_one,quote_set,interpretation] using templateCode_set (0 : V)

/-- The code map is the already verified general formula recursion. -/
noncomputable def translateCode (code : V) : V := (templates : Templates language Target V).formula code

instance translateCode_definable : 𝚺ᴬ₁-Function₁ (translateCode : V → V) :=
  Templates.formula_definable templates

instance translateCode_definable' (Γ n) : Γᴬ_[n+1]-Function₁ (translateCode : V → V) :=
  translateCode_definable.of_sigmaOne

theorem translateCode_quote {n : Nat} (formula : Semiproposition language n) :
    translateCode (⌜formula⌝ : V) = ⌜interpretation.translate formula⌝ :=
  templates.formula_quote interpretation templates_quotes formula

theorem translateCode_quote_closed {n : Nat} (formula : Semisentence language n) :
    translateCode (⌜formula⌝ : V) = ⌜interpretation.translate formula⌝ :=
  templates.formula_quote_closed interpretation templates_quotes formula

end OpenTuring.Theory.NFU.Foundation.Applicative
