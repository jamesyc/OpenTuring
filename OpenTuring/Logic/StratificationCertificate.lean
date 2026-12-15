module

public import OpenTuring.Logic.Stratification

/-! Finite, executable witnesses for NF stratification. Bound variables carry
their integer type labels in the syntax; free-variable labels form a finite
list. The checker verifies scope as well as all type equations. Its soundness
and completeness identify it with the existing logical stratification.
-/

@[expose] public section
namespace OpenTuring.Theory.NF
open OpenTuring.Logic.Membership

inductive TypeAnnotatedFormula where
  | bot
  | mem (left right : Nat)
  | eq (left right : Nat)
  | and (left right : TypeAnnotatedFormula)
  | or (left right : TypeAnnotatedFormula)
  | imp (left right : TypeAnnotatedFormula)
  | all (type : Int) (body : TypeAnnotatedFormula)
  | ex (type : Int) (body : TypeAnnotatedFormula)
  deriving DecidableEq, Repr

namespace TypeAnnotatedFormula

def formula : TypeAnnotatedFormula → Formula
  | .bot => .bot
  | .mem i j => .mem i j
  | .eq i j => .eq i j
  | .and p q => .and p.formula q.formula
  | .or p q => .or p.formula q.formula
  | .imp p q => .imp p.formula q.formula
  | .all _type body => .all body.formula
  | .ex _type body => .ex body.formula

def types (labels : List Int) (index : Nat) : Int := labels.getD index 0

theorem types_cons (labels : List Int) (type : Int) :
    types (type :: labels) = pushValue (types labels) type := by
  funext index
  cases index <;> rfl

def check (labels : List Int) : TypeAnnotatedFormula → Bool
  | .bot => true
  | .mem i j => decide (i < labels.length ∧ j < labels.length ∧ types labels i + 1 = types labels j)
  | .eq i j => decide (i < labels.length ∧ j < labels.length ∧ types labels i = types labels j)
  | .and p q | .or p q | .imp p q => p.check labels && q.check labels
  | .all type body | .ex type body => body.check (type :: labels)

theorem sound (p : TypeAnnotatedFormula) (labels : List Int)
    (checked : p.check labels = true) :
    Bound p.formula labels.length ∧ StratifiedAt (types labels) p.formula := by
  induction p generalizing labels with
  | bot => exact ⟨trivial, trivial⟩
  | mem i j | eq i j =>
    have h := of_decide_eq_true checked
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  | and p q hp hq | or p q hp hq | imp p q hp hq =>
    have checks : p.check labels = true ∧ q.check labels = true := by
      simpa only [check, Bool.and_eq_true] using checked
    obtain ⟨bp, tp⟩ := hp labels checks.1
    obtain ⟨bq, tq⟩ := hq labels checks.2
    exact ⟨⟨bp, bq⟩, tp, tq⟩
  | all type body induction | ex type body induction =>
    obtain ⟨bound, typed⟩ := induction (type :: labels) checked
    refine ⟨bound, type, ?_⟩
    simpa only [types_cons] using typed

theorem complete (p : Formula) (labels : List Int)
    (bound : Bound p labels.length) (typed : StratifiedAt (types labels) p) :
    ∃ annotated : TypeAnnotatedFormula, annotated.formula = p ∧ annotated.check labels = true := by
  induction p generalizing labels with
  | bot => exact ⟨.bot, rfl, rfl⟩
  | mem i j => exact ⟨.mem i j, rfl, decide_eq_true ⟨bound.1, bound.2, typed⟩⟩
  | eq i j => exact ⟨.eq i j, rfl, decide_eq_true ⟨bound.1, bound.2, typed⟩⟩
  | and p q hp hq | or p q hp hq | imp p q hp hq =>
    obtain ⟨ap, ep, cp⟩ := hp labels bound.1 typed.1
    obtain ⟨aq, eq, cq⟩ := hq labels bound.2 typed.2
    subst p
    subst q
    first
    | exact ⟨.and ap aq, rfl, by simp only [check, cp, cq, Bool.true_and]⟩
    | exact ⟨.or ap aq, rfl, by simp only [check, cp, cq, Bool.true_and]⟩
    | exact ⟨.imp ap aq, rfl, by simp only [check, cp, cq, Bool.true_and]⟩
  | all body induction | ex body induction =>
    obtain ⟨type, typed⟩ := typed
    have typed' : StratifiedAt (types (type :: labels)) body := by
      simpa only [types_cons] using typed
    obtain ⟨annotated, eq, checked⟩ := induction (type :: labels) bound typed'
    first
    | exact ⟨.all type annotated, congrArg Formula.all eq, checked⟩
    | exact ⟨.ex type annotated, congrArg Formula.ex eq, checked⟩

end TypeAnnotatedFormula
end OpenTuring.Theory.NF
