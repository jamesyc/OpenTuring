module
public import OpenTuring.Arithmetic.Interpretation.MarkedGraph
public import OpenTuring.Arithmetic.Interpretation.PolynomialCalculation
public import OpenTuring.Arithmetic.Interpretation.GraphInputSemantics
public import OpenTuring.Arithmetic.Interpretation.DirectReading

/-! Literal closed source formulas for arithmetic term graphs. The value
occupies slot zero, the independent marker slot one, and the ordinary term
arguments occupy the remaining slots. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Interpretation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open OpenTuring.FirstOrder
variable {Target : Language} (ι : Interp Target)

theorem tpl_emb {k n : Nat} (formula : Semisentence Target k)
    (arguments : Fin k → ClosedSemiterm Target n) :
    (Rewriting.emb (tplFor formula arguments) : Semiproposition Target n) =
      tplFor formula (fun i => Rew.emb (arguments i)) := by
  simp [tplFor,Rewriting.emb_subst_eq_subst_emb,Rewriting.emb]

theorem pushV_emb {n : Nat} (d : Nat) (index : Fin (n+d)) :
    (fun i => Rew.emb (pushVFor (Target := Target) (ξ := Empty) d index i) :
      Fin (n+1) → Semiterm Target ℕ (n+d)) = pushVFor d index := by
  funext i
  cases i using Fin.cases <;> simp [pushVFor]

theorem Gx_emb {n : Nat} (marker : ClosedSemiterm Target n)
    (term : ArithmeticSemiterm Empty n) :
    (Rewriting.emb (GxFor ι marker term) : Semiproposition Target (n+1)) =
      GxFor ι (Rew.emb marker) (Rew.emb term) := by
  induction term with
  | bvar i =>
    simp [GxFor,tpl_emb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,← Rew.emb_bShift_term]
  | fvar i => exact i.elim
  | func symbol terms ih =>
    cases symbol <;>
      simp [GxFor,tpl_emb,Rewriting.emb_subst_eq_subst_emb,ih,
        Matrix.comp_vecCons',Matrix.constant_eq_singleton,← Rew.emb_bShift_term]
    all_goals
      constructor
      all_goals
        congr 1
        funext i
        cases i using Fin.cases <;> simp [pushVFor]

def closedGraph {n : Nat} (term : ArithmeticSemiterm Empty n) : Semisentence Target (n+2) :=
  GxFor ι (#0) (Rew.bShift term)

section Coding
variable [Target.Encodable] [Target.LORDefinable]
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable [OpenTuring.FirstOrder.RelationalLanguage Target V]
open Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

omit [OpenTuring.FirstOrder.RelationalLanguage Target V] in
theorem quote_Gx_closed {n : Nat} (marker : ClosedSemiterm Target n)
    (term : ArithmeticSemiterm Empty n) :
    (⌜GxFor ι marker term⌝ : Bootstrapping.Semiformula V Target (n+1)) =
      markedGraph ι (⌜marker⌝ : Bootstrapping.Semiterm V Target n)
        (⌜term⌝ : Bootstrapping.Semiterm V ℒₒᵣ n) := by
  ext
  simp only [Sentence.typed_quote_def,← Semiformula.quote_def,Gx_emb,
    quote_Gx,markedGraph_val,← Semiterm.empty_quote_def,← Semiterm.empty_quote_eq]

theorem closedGraph_at {n : Nat} (term : ArithmeticSemiterm Empty n)
    (marker output : Bootstrapping.Term V Target) (arguments : Fin n → Bootstrapping.Term V Target) :
    (⌜closedGraph ι term⌝ : Bootstrapping.Semiformula V Target (n+2)).subst
        (output :> marker :> arguments) =
      NumeralPrinter.Polynomial.graphAt ι marker
        (NumeralPrinter.Polynomial.instantiate arguments term) output := by
  rw [closedGraph,quote_Gx_closed,markedGraph_at]
  simp only [Semiterm.empty_typed_quote_bvar,Bootstrapping.Semiterm.substs_bvar,
    Matrix.cons_val_zero]
  rw [NumeralPrinter.Polynomial.instantiate_quote]
  congr 2
  rw [Semiterm.empty_typed_quote_def,← Rew.emb_bShift_term,
    Semiterm.typed_quote_bShift,Bootstrapping.Semiterm.bShift_substs_succ]
  rfl

end Coding

end OpenTuring.Arithmetic.Interpretation
