module
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Coding

/-! Substitution and quotation for syntax without free variables. -/
@[expose] public section
namespace OpenTuring.FirstOrder.ClosedQuotation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

@[simp] theorem term_subst {n m : Nat} (term : ClosedSemiterm L n)
    (arguments : Fin n → ClosedSemiterm L m) :
    (⌜Rew.subst arguments term⌝ : Bootstrapping.Semiterm V L m) =
      (⌜term⌝ : Bootstrapping.Semiterm V L n).subst (fun i => ⌜arguments i⌝) := by
  induction term with
  | bvar i => simp
  | fvar i => exact i.elim
  | func f terms ih => simp [Rew.func,ih]; rfl

@[simp] theorem formula_subst {n m : Nat} (formula : Semisentence L n)
    (arguments : Fin n → ClosedSemiterm L m) :
    (⌜formula ⇜ arguments⌝ : Bootstrapping.Semiformula V L m) =
      (⌜formula⌝ : Bootstrapping.Semiformula V L n).subst (fun i => ⌜arguments i⌝) := by
  rw [Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,
    FFL.FirstOrder.Semiformula.typed_quote_substs]
  rfl

end OpenTuring.FirstOrder.ClosedQuotation
