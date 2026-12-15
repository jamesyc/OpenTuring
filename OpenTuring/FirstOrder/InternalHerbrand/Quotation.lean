module
public import OpenTuring.FirstOrder.InternalHerbrand.Shape
public import OpenTuring.FirstOrder.InternalHerbrand.Rewriting
public import OpenTuring.FirstOrder.ClosedQuotation

/-! Quotation preserves quantifier-free matrices and existential prefixes.
This connects fixed ordinary clause syntax to the internal recognizer. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalHerbrand
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

theorem quote_neg {n : Nat} (p : Semisentence L n) :
    (⌜∼p⌝ : V) = neg L (⌜p⌝ : V) := by
  simp [Sentence.quote_eq]

theorem quantifierFree_quote {n : Nat} (p : Semisentence L n) :
    IsQuantifierFree L (⌜p⌝ : V) ↔ p.Open := by
  induction p using FFL.FirstOrder.Semiformula.rec' with
  | hverum => simp [IsQuantifierFree,Sentence.quote_verum]
  | hfalsum => simp [IsQuantifierFree,Sentence.quote_falsum]
  | hrel r v =>
    simp [IsQuantifierFree,Sentence.quote_def,FFL.FirstOrder.Semiformula.quote_def]
  | hnrel r v =>
    simp [IsQuantifierFree,Sentence.quote_def,FFL.FirstOrder.Semiformula.quote_def]
  | hand p q ihp ihq =>
    simp [quantifierFree_and,ihp,ihq]
  | hor p q ihp ihq =>
    simp [quantifierFree_or,ihp,ihq]
  | hall p _ => simp [IsQuantifierFree]
  | hexs p _ => simp [IsQuantifierFree]

theorem quantifierFree_quote_subst {n m : Nat} (p : Semisentence L n) (shape : p.Open)
    (arguments : Fin n → Bootstrapping.Semiterm V L m) :
    IsQuantifierFree L ((⌜p⌝ : Bootstrapping.Semiformula V L n).subst arguments).val := by
  change prefixShape L (subst L (SemitermVec.val arguments) (⌜p⌝ : Bootstrapping.Semiformula V L n).val) = 0
  rw [prefixShape_subst (Bootstrapping.Semiformula.isSemiformula _)
    (SemitermVec.isSemitermVec arguments)]
  have result := (quantifierFree_quote (V := V) p).mpr shape
  simpa only [IsQuantifierFree,Sentence.quote_eq] using result

theorem prefix_quote_existsClosure {n : Nat} (p : Semisentence L n)
    (shape : IsExistentialPrefix L (⌜p⌝ : V)) :
    IsExistentialPrefix L (⌜∃¹* p⌝ : V) := by
  induction n with
  | zero => exact shape
  | succ n ih =>
    apply ih (∃¹ p)
    simpa only [Sentence.quote_ex,prefix_exs (Sentence.quote_isUFormula p)] using shape

theorem prefix_quote_neg_allClosure {n : Nat} (p : Semisentence L n) (shape : p.Open) :
    IsExistentialPrefix L (neg L (⌜∀¹* p⌝ : V)) := by
  rw [← quote_neg,FFL.FirstOrder.Semiformula.neg_allClosure]
  apply prefix_quote_existsClosure
  exact ((quantifierFree_quote (∼p)).mpr (by simpa using shape)).existential

end OpenTuring.FirstOrder.InternalHerbrand
