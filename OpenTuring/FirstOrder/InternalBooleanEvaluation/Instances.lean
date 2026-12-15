module
public import OpenTuring.FirstOrder.InternalBooleanEvaluation.Grounding
public import OpenTuring.FirstOrder.ClosedQuotation

/-! Agreement of internal Boolean evaluation with an ordinary open matrix
instantiated by arbitrary internal terms. The finite table need agree with
the chosen atomic relation only on the actual support of that instance. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalBooleanEvaluation.AtomicKey
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.InternalTermEvaluation
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable (a : AtomicKey L V) (algebra : Algebra V) (default : Nat)

local instance (arity : Nat) : GödelQuote (L.Rel arity) V :=
  Bootstrapping.gödelQuoteRel (L := L) arity

def Represents (truth : V → Prop) (source : Tarski.Structure L V) : Prop :=
  ∀ {k : Nat} (symbol : L.Rel k) (values : Fin k → V),
    truth (a.key (k : V) ⌜symbol⌝ (matrixToVec values)) ↔ source.rel symbol values

theorem eval_rel_one (table : V) {k r ts : V} (hr : L.IsRel k r) (ht : IsUTermVec L k ts) :
    a.eval table (^rel k r ts) = 1 ↔ a.key k r ts ∈ table := by
  classical
  rw [a.eval_rel table hr ht]
  by_cases h : a.key k r ts ∈ table <;> simp [h]

theorem eval_nrel_one (table : V) {k r ts : V} (hr : L.IsRel k r) (ht : IsUTermVec L k ts) :
    a.eval table (^nrel k r ts) = 1 ↔ a.key k r ts ∉ table := by
  classical
  rw [a.eval_nrel table hr ht]
  by_cases h : a.key k r ts ∈ table <;> simp [h]

set_option maxHeartbeats 800000 in
theorem instance_eval (source : Tarski.Structure L V) (compatible : algebra.Compatible source)
    (truth : V → Prop) (represented : a.Represents truth source)
    {n : Nat} (p : Semisentence L n) (shape : p.Open)
    (arguments : Fin n → Bootstrapping.Term V L) (table : V)
    (correct : ∀ key ∈ (a.grounded algebra default).support
        ((⌜p⌝ : Bootstrapping.Semiformula V L n).subst arguments).val,
      key ∈ table ↔ truth key) :
    (a.grounded algebra default).eval table
        ((⌜p⌝ : Bootstrapping.Semiformula V L n).subst arguments).val = 1 ↔
      p.Eval (s := source) (fun i => algebra.eval L 0 (default : V) (arguments i).val) Empty.elim := by
  induction p using FFL.FirstOrder.Semiformula.rec' with
  | @hrel n k symbol terms =>
    change _ = 1 ↔ source.rel symbol (fun i => (terms i).val
      (fun j => algebra.eval L 0 (default : V) (arguments j).val) Empty.elim)
    change (a.grounded algebra default).eval table
      ((Bootstrapping.Semiformula.rel symbol
        (fun i => (⌜terms i⌝ : Bootstrapping.Semiterm V L _))).subst arguments).val = 1 ↔ _
    rw [Bootstrapping.Semiformula.substs_rel]
    change (a.grounded algebra default).eval table
      (^rel _ ⌜symbol⌝ (SemitermVec.val
        (fun i => (⌜terms i⌝ : Bootstrapping.Semiterm V L _).subst arguments))) = 1 ↔ _
    rw [eval_rel_one _ table (codeIn_rel_quote symbol) (SemitermVec.isUTermVec _)]
    have member : (a.grounded algebra default).key (k : V) ⌜symbol⌝
        (SemitermVec.val (fun i => (⌜terms i⌝ : Bootstrapping.Semiterm V L _).subst arguments)) ∈
        (a.grounded algebra default).support
          ((⌜FFL.FirstOrder.Semiformula.rel symbol terms⌝ : Bootstrapping.Semiformula V L _).subst arguments).val := by
      change _ ∈ (a.grounded algebra default).support
        ((Bootstrapping.Semiformula.rel symbol (fun i => (⌜terms i⌝ : Bootstrapping.Semiterm V L _))).subst arguments).val
      rw [Bootstrapping.Semiformula.substs_rel]
      change _ ∈ (a.grounded algebra default).support (^rel _ _ _)
      rw [support_rel _ (codeIn_rel_quote symbol) (SemitermVec.isUTermVec _)]
      simp only [mem_singleton_iff]
      rfl
    apply (correct _ member).trans
    rw [a.grounded_substitution algebra default source compatible]
    exact represented symbol _
  | @hnrel n k symbol terms =>
    change _ = 1 ↔ ¬ source.rel symbol (fun i => (terms i).val
      (fun j => algebra.eval L 0 (default : V) (arguments j).val) Empty.elim)
    change (a.grounded algebra default).eval table
      ((Bootstrapping.Semiformula.nrel symbol
        (fun i => (⌜terms i⌝ : Bootstrapping.Semiterm V L _))).subst arguments).val = 1 ↔ _
    rw [Bootstrapping.Semiformula.substs_nrel]
    change (a.grounded algebra default).eval table
      (^nrel _ ⌜symbol⌝ (SemitermVec.val
        (fun i => (⌜terms i⌝ : Bootstrapping.Semiterm V L _).subst arguments))) = 1 ↔ _
    rw [eval_nrel_one _ table (codeIn_rel_quote symbol) (SemitermVec.isUTermVec _)]
    apply not_congr
    have member : (a.grounded algebra default).key (k : V) ⌜symbol⌝
        (SemitermVec.val (fun i => (⌜terms i⌝ : Bootstrapping.Semiterm V L _).subst arguments)) ∈
        (a.grounded algebra default).support
          ((⌜FFL.FirstOrder.Semiformula.nrel symbol terms⌝ : Bootstrapping.Semiformula V L _).subst arguments).val := by
      change _ ∈ (a.grounded algebra default).support
        ((Bootstrapping.Semiformula.nrel symbol (fun i => (⌜terms i⌝ : Bootstrapping.Semiterm V L _))).subst arguments).val
      rw [Bootstrapping.Semiformula.substs_nrel]
      change _ ∈ (a.grounded algebra default).support (^nrel _ _ _)
      rw [support_nrel _ (codeIn_rel_quote symbol) (SemitermVec.isUTermVec _)]
      simp only [mem_singleton_iff]
      rfl
    apply (correct _ member).trans
    rw [a.grounded_substitution algebra default source compatible]
    exact represented symbol _
  | hverum => simp
  | hfalsum => simp
  | hand p q ihp ihq =>
    have parts : p.Open ∧ q.Open := by simpa using shape
    simp only [LCWQIsoGödelQuote.and,Bootstrapping.Semiformula.substs_and,
      Bootstrapping.Semiformula.val_and] at correct ⊢
    rw [eval_and _ table (Bootstrapping.Semiformula.isUFormula _)
      (Bootstrapping.Semiformula.isUFormula _),bitAnd_one_iff]
    rw [support_and _ (Bootstrapping.Semiformula.isUFormula _)
      (Bootstrapping.Semiformula.isUFormula _)] at correct
    exact (ihp parts.1 arguments (fun key inside => correct key (mem_cup_iff.mpr (.inl inside)))).and
      (ihq parts.2 arguments (fun key inside => correct key (mem_cup_iff.mpr (.inr inside))))
  | hor p q ihp ihq =>
    have parts : p.Open ∧ q.Open := by simpa using shape
    simp only [LCWQIsoGödelQuote.or,Bootstrapping.Semiformula.substs_or,
      Bootstrapping.Semiformula.val_or] at correct ⊢
    rw [eval_or _ table (Bootstrapping.Semiformula.isUFormula _)
      (Bootstrapping.Semiformula.isUFormula _),bitOr_one_iff]
    rw [support_or _ (Bootstrapping.Semiformula.isUFormula _)
      (Bootstrapping.Semiformula.isUFormula _)] at correct
    exact (ihp parts.1 arguments (fun key inside => correct key (mem_cup_iff.mpr (.inl inside)))).or
      (ihq parts.2 arguments (fun key inside => correct key (mem_cup_iff.mpr (.inr inside))))
  | hall p _ => simp at shape
  | hexs p _ => simp at shape

end OpenTuring.FirstOrder.InternalBooleanEvaluation.AtomicKey
