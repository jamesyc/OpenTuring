module
public import OpenTuring.Theory.NF.FinitePresentation.WK.Syntax
public import OpenTuring.Theory.NF.FinitePresentation.Foundation.Coding
public import OpenTuring.Theory.NF.FiniteAxioms.Coding
public import OpenTuring.FirstOrder.RelationalCodeInclusion.Proofs

/-! The concrete source and target relation tables use the same codes.
The relational translation therefore preserves literal term/formula codes.
The inclusion theorem below covers arbitrary internal codes as well. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FinitePresentation.WK
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder

theorem relation_encode {k : Nat} (r : Language.Set.Rel k) :
    Encodable.encode (relation r) = Encodable.encode r := by cases r <;> rfl

theorem term_encode {ξ : Type u} [Encodable ξ] {n : Nat} (t : Semiterm ℒₛₑₜ ξ n) :
    Encodable.encode (interpretation.terms.translate t) = Encodable.encode t := by
  cases t with
  | bvar i => rfl
  | fvar x => rfl
  | func f _ => exact nomatch f

theorem translate_rel {ξ : Type u} {n k : Nat} (r : Language.Set.Rel k)
    (values : Fin k → Semiterm ℒₛₑₜ ξ n) :
    translate (.rel r values) = .rel (relation r) (fun i => interpretation.terms.translate (values i)) := by
  simp [translate,interpretation,FormulaInterpretation.translate_rel,Function.comp_def]

theorem translate_nrel {ξ : Type u} {n k : Nat} (r : Language.Set.Rel k)
    (values : Fin k → Semiterm ℒₛₑₜ ξ n) :
    translate (.nrel r values) = .nrel (relation r) (fun i => interpretation.terms.translate (values i)) := by
  simp [translate,interpretation,FormulaInterpretation.translate_nrel,Function.comp_def]

theorem formula_encode {ξ : Type u} [Encodable ξ] {n : Nat} (p : Semiformula ℒₛₑₜ ξ n) :
    Encodable.encode (translate p) = Encodable.encode p := by
  induction p using Semiformula.rec' with
  | hrel r values =>
    rw [WK.translate_rel,Semiformula.encode_rel,Semiformula.encode_rel,relation_encode]
    simp only [term_encode]
  | hnrel r values =>
    rw [WK.translate_nrel,Semiformula.encode_nrel,Semiformula.encode_nrel,relation_encode]
    simp only [term_encode]
  | hverum => rfl
  | hfalsum => rfl
  | hand p q hp hq => exact congrArg₂ (fun a b => Nat.pair 4 (Nat.pair a b) + 1) hp hq
  | hor p q hp hq => exact congrArg₂ (fun a b => Nat.pair 5 (Nat.pair a b) + 1) hp hq
  | hall p hp => exact congrArg (fun a => Nat.pair 6 a + 1) hp
  | hexs p hp => exact congrArg (fun a => Nat.pair 7 a + 1) hp

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem quote_translate {n : Nat} (p : Semisentence ℒₛₑₜ n) :
    (⌜translate p⌝ : V) = (⌜p⌝ : V) := by
  rw [Sentence.quote_eq_encode,Sentence.quote_eq_encode,formula_encode]

theorem relation_included (k r : V) : (ℒₛₑₜ).IsRel k r → FiniteAxioms.language.IsRel k r := by
  rw [OpenTuring.FirstOrder.MembershipLanguage.set_isRel]
  rintro ⟨rfl,rfl | rfl⟩
  all_goals
    change V ⊧/![2,_] FiniteAxioms.relationRecognition.formula.val
    simp [FiniteAxioms.relationRecognition]

end OpenTuring.Theory.NF.FinitePresentation.WK
