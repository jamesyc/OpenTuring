module
public import I0_387.Source.ArithmeticCalculus

@[expose] public section

/-! A proof-search calculus specified by two closed expression trees and
one AX ordering. Arithmetic formulas retain the expression trees. -/
open OpenTuring.Search.CounterExpressions
namespace I0_387Native
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Calculus.TaggedExpressions

structure CalculusConfig where
  order : Bool
  choice : (CounterExpr 9)
  rank : (CounterExpr 9)
  choice_closed : choice.closed = true
  rank_closed : rank.closed = true

namespace CalculusConfig

def choiceCode (C : CalculusConfig) := C.choice.eval (fun _ => 0)
def rankCode (C : CalculusConfig) := C.rank.eval (fun _ => 0)

def proofDef (C : CalculusConfig) : 𝚺ᴬ₁.Semisentence 1 :=
  .mkSigma “f. ∃ choice rank, !(C.choice.graphOn (n := 1) (fun _ => 0)) choice ∧
    !(C.rank.graphOn (n := 1) (fun _ => 0)) rank ∧
    !(ArithmeticPredicate.bookDef C.order) f choice rank”

def revised : CalculusConfig :=
  ⟨true, SymbolicCodes.expression I0_387.Source.choice, SymbolicCodes.expression I0_387.Source.revised.rank,
    SymbolicCodes.expression_closed _, SymbolicCodes.expression_closed _⟩

theorem revised_choice : revised.choiceCode = NativeRules.choiceCode := SymbolicCodes.expression_nat _ _
theorem revised_rank : revised.rankCode = NativeRules.rankCode := SymbolicCodes.expression_nat _ _

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable abbrev Prov (C : CalculusConfig) :=
  ArithmeticCalculus.Prov C.order (C.choiceCode : V) (C.rankCode : V)

noncomputable def rules (C : CalculusConfig) : NativeHilbert.Rules (modelCodes (V := V) 4) :=
  ArithmeticCalculus.rules C.order (C.choiceCode : V) (C.rankCode : V)

theorem proofDef_eval (C : CalculusConfig) (f : V) : (proofDef C).val.Evalb ![f] ↔ C.Prov f := by
  have choice (x : V) : (C.choice.graphOn (fun _ => 0)).val.Eval (fun _ : Fin 1 => x) Empty.elim ↔ x = (C.choiceCode : V) := by
    change (C.choice.graphOn (fun _ => 0)).val.Evalb (fun _ : Fin 1 => x) ↔ _
    rw [CounterExpr.graphOn_eval, CounterExpr.eval_closed _ C.choice_closed]
    rfl
  have rank (x : V) : (C.rank.graphOn (fun _ => 0)).val.Eval (fun _ : Fin 1 => x) Empty.elim ↔ x = (C.rankCode : V) := by
    change (C.rank.graphOn (fun _ => 0)).val.Evalb (fun _ : Fin 1 => x) ↔ _
    rw [CounterExpr.graphOn_eval, CounterExpr.eval_closed _ C.rank_closed]
    rfl
  have book (f c r : V) : (ArithmeticPredicate.bookDef C.order).val.Eval
      (f :> c :> fun _ : Fin 1 => r) Empty.elim ↔ ArithmeticCalculus.Prov C.order c r f := by
    simpa only [Matrix.vec_single_eq_const] using ArithmeticPredicate.book_eval C.order f c r
  simp [proofDef, choice, rank, book, Prov, Matrix.comp_vecCons', Function.comp_def]

def refutable (C : CalculusConfig) : 𝚺ᴬ₁.Sentence :=
  .mkSigma “∃ f, f = 1 ∧ !(proofDef C) f”

theorem refutable_eval (C : CalculusConfig) :
    C.refutable.val.Evalb (![] : Fin 0 → V) ↔ C.Prov (1 : V) := by
  simp [refutable, ArithmeticPredicate.numeral_operator, Matrix.comp_vecCons', Function.comp_def]
  exact C.proofDef_eval (1 : V)

/-- Proof books in a well-founded model are equivalent to finite derivations using the
literal AX rules. The PA calibration itself uses model-internal books. -/
theorem prov_iff_finite_derivation (C : CalculusConfig)
    (wellFounded : WellFounded ((· < ·) : V → V → Prop)) (f : V) :
    C.Prov f ↔ I0_387.Source.Derives ArithmeticCalculus.constructors 0
      (C.choiceCode : V) (C.rankCode : V) C.order f := by
  constructor
  · intro proof
    obtain ⟨book, ⟨_, checked⟩, line, inBook, goal⟩ := proof
    rw [← goal]
    have valid (i : V) (inside : i < lh book) :
        I0_387.Source.Derives ArithmeticCalculus.constructors 0
          (C.choiceCode : V) (C.rankCode : V) C.order (znth book i) := by
      induction i using wellFounded.induction with
      | h i ih =>
        have earlier := checked i inside
        change OpenTuring.Calculus.SevenHead.Books.Line _ _ _ book i (znth book i) at earlier
        rw [ArithmeticPredicate.line_iff] at earlier
        rcases earlier with h | h | h | ⟨a,b,c,x,h⟩ | ⟨a,b,c,ha,hb,h⟩ |
          ⟨label,j,hj,h⟩ | ⟨j,hj,k,hk,h⟩
        · rw [h]; exact .zero
        · rw [h]; exact .choiceAx
        · rw [h]; exact .rankAx
        · exact .head a b c x h
        · rw [h]; exact .guard a b c ha hb
        · rw [h]; exact .gen label (ih j hj (hj.trans inside))
        · have implication := ih k hk (hk.trans inside)
          rw [h] at implication
          exact .mp (ih j hj (hj.trans inside)) implication
    exact valid line inBook
  · exact ArithmeticCalculus.from_derives

end CalculusConfig
end I0_387Native
