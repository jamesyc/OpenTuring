module

public import ZF171.Logic.InterpretedRun
public import ZF171.Internal.PAImplication
public import OpenTuring.ClassicalProof.Arithmetic.Completeness
public import OpenTuring.Arithmetic.Model.Curried

open OpenTuring.Logic.Membership

/-! Translate O'Rear proof arithmetic with named variables into Mathlib's
bounded arithmetic formulas and the ordinary membership-only set language. -/

@[expose] public section

namespace ZF171.Logic.NamedPA
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.ClassicalProof OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.Translation
open OpenTuring.Theory.ZF.ORear.Internal

variable {A : Type} [L_arith.Structure A]
local instance namedStructure : PAStructure A := ⟨zeroA A,succA A,addA A,mulA A⟩

abbrev Tm (n : Nat) := L_arith.Term (_root_.Empty ⊕ Fin n)

def term {n : Nat} (ρ : Nat → Tm n) : PATerm → Tm n
  | .var x => ρ x
  | .zero => tZero
  | .succ t => tSucc (term ρ t)
  | .add s t => tAdd (term ρ s) (term ρ t)
  | .mul s t => tMul (term ρ s) (term ρ t)

def under {n : Nat} (ρ : Nat → Tm n) (j : Nat) (i : Nat) : Tm (n+1) :=
  if i=j then bvarA (Fin.last n) else liftT (Nat.le_succ n) (ρ i)

def bounded : {n : Nat} → (Nat → Tm n) → PAFormula → L_arith.BoundedFormula _root_.Empty n
  | _, _, .bot => ⊥
  | _, ρ, .eq s t => eqFA (term ρ s) (term ρ t)
  | _, ρ, .and p q => bounded ρ p ⊓ bounded ρ q
  | _, ρ, .or p q => bounded ρ p ⊔ bounded ρ q
  | _, ρ, .imp p q => (bounded ρ p).imp (bounded ρ q)
  | _, ρ, .all j p => (bounded (under ρ j) p).all
  | _, ρ, .ex j p => (bounded (under ρ j) p).ex

private theorem term_correct {n : Nat} (ρ : Nat → Tm n) (v : Fin n → A) (t : PATerm) :
    (term ρ t).realize (Sum.elim default v) =
      PATerm.evalIn (fun i => (ρ i).realize (Sum.elim default v)) t := by
  induction t with
  | var => rfl
  | zero => exact realize_tZero _ _
  | succ t ih => exact (realize_tSucc _ _ _).trans (congrArg (succA A) ih)
  | add s t ih jh => rw [term,realize_tAdd,ih,jh]; rfl
  | mul s t ih jh => rw [term,realize_tMul,ih,jh]; rfl

private theorem under_val {n : Nat} (ρ : Nat → Tm n) (v : Fin n → A) (j : Nat) (a : A) :
    (fun i => (under ρ j i).realize (Sum.elim default (Fin.snoc v a))) =
      Function.update (fun i => (ρ i).realize (Sum.elim default v)) j a := by
  funext i
  by_cases h : i=j
  · subst i
    simp [under,bvarA]
  · simp [under,h,realize_liftT_succ]

theorem bounded_correct {n : Nat} (ρ : Nat → Tm n) (v : Fin n → A) (φ : PAFormula) :
    (bounded ρ φ).Realize default v ↔ PAFormula.HoldsIn (fun i => (ρ i).realize (Sum.elim default v)) φ := by
  induction φ generalizing n with
  | bot => rfl
  | eq s t => simp [bounded,PAFormula.HoldsIn,eqFA,term_correct]
  | and p q ih jh => exact BoundedFormula.realize_inf.trans (and_congr (ih _ _) (jh _ _))
  | or p q ih jh => exact BoundedFormula.realize_sup.trans (or_congr (ih _ _) (jh _ _))
  | imp p q ih jh => exact imp_congr (ih _ _) (jh _ _)
  | all j φ ih =>
    change (∀ a : A, (bounded _ φ).Realize default (Fin.snoc v a)) ↔ ∀ _, _
    exact forall_congr' fun a => by rw [ih, under_val]
  | ex j φ ih =>
    rw [bounded,BoundedFormula.realize_ex]
    change _ ↔ ∃ a : A, PAFormula.HoldsIn (Function.update _ j a) φ
    exact exists_congr fun a => by rw [ih, under_val]

private theorem definable_named (φ : PAFormula) (j : Nat) (v : Nat → A) :
    Definable1 A (fun a => PAFormula.HoldsIn (Function.update v j a) φ) := by
  let k := PAFormula.maxVar φ
  let ps : Fin k → A := fun i => v i.val
  let ρ : Nat → Tm (k+1) := fun i =>
    if i=j then bvarA (Fin.last k) else if hi : i<k then bvarA (Fin.castSucc ⟨i,hi⟩) else tZero
  refine ⟨k, ps, bounded ρ φ, fun xs => ?_⟩
  rw [Fin.append_right_eq_snoc, bounded_correct]
  symm
  apply holdsIn_congr
  intro i hfree
  have hi : i < k := lt_maxVar_of_hasFree hfree
  by_cases e : i=j
  · subst i
    simp [ρ,bvarA]
  · simp [ρ,bvarA,e,hi,ps]
    exact Fin.snoc_castSucc (α := fun _ => A) (xs 0) ps ⟨i,hi⟩

private theorem model (hPA : A ⊨ PA) : PAModel A where
  toOperationLaws := basicLaws_of_model hPA
  ind := fun j φ _ v hz hs a => pa_induction hPA (definable_named φ j v) hz hs a

private theorem to_named_term {n : Nat} (t : Tm n) (v : Nat → A) (xs : Fin n → A)
    (h : ∀ i : Fin n, v i.val = xs i) :
    PATerm.evalIn v (termToPA t) = t.realize (Sum.elim default xs) := by
  induction t with
  | var i => rcases i with i|i; exact _root_.Empty.elim i; exact h i
  | func f ts ih =>
    cases f with
    | zero =>
      exact congrArg (Structure.funMap (L := L_arith) ArithFunc.zero) (Subsingleton.elim _ _)
    | succ =>
      change succA A (PATerm.evalIn v (termToPA (ts 0))) = _
      rw [ih]
      apply congrArg (Structure.funMap (L := L_arith) ArithFunc.succ)
      funext i; rw [Subsingleton.elim i (0 : Fin 1)]; rfl
    | add | mul =>
      simp only [termToPA,PATerm.evalIn,ih,Term.realize]
      apply congrArg (Structure.funMap (L := L_arith) _)
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rw [Subsingleton.elim j (0 : Fin 1)]
        rfl

private theorem to_named_formula {n : Nat} (φ : L_arith.BoundedFormula _root_.Empty n)
    (v : Nat → A) (xs : Fin n → A) (h : ∀ i : Fin n, v i.val = xs i) :
    PAFormula.HoldsIn v (bfToPA φ) ↔ φ.Realize default xs := by
  induction φ generalizing v with
  | falsum => rfl
  | equal s t => simp [bfToPA,PAFormula.HoldsIn,to_named_term _ v xs h,BoundedFormula.Realize]
  | rel r ts => exact _root_.Empty.elim r
  | imp p q ih jh => exact imp_congr (ih v _ h) (jh v _ h)
  | @all n p ih =>
    change (∀ a : A, PAFormula.HoldsIn (Function.update v n a) (bfToPA p)) ↔ ∀ _, _
    apply forall_congr'
    intro a
    apply ih
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [Function.update_of_ne (Nat.ne_of_lt j.isLt),h]

/-- The closed arithmetic formula translating O'Rear refutation under the
zero assignment; the named sentence is closed. -/
def refutationBF : L_arith.Sentence := bounded (n := 0) (fun _ => tZero) paZFInconsistent

set_option maxHeartbeats 2000000 in
theorem halts_of_refutation (hPA : A ⊨ PA) (h : A ⊨ refutationBF) :
    A ⊨ sigma1Halts ZF171.Verification.candidate := by
  let _ := model hPA
  let v : Nat → A := fun _ => zeroA A
  have henv : (fun _ : Nat => (tZero (α := _root_.Empty) (n := 0)).realize
      (Sum.elim default (default : Fin 0 → A))) = v := by
    funext i
    exact realize_tZero _ _
  have href := (bounded_correct (A := A) (n := 0) (fun _ => tZero) default paZFInconsistent).mp h
  rw [henv] at href
  have hp : PAFormula.HoldsIn v (bfToPA (sigma1Halts ZF171.Verification.candidate)) :=
    (paProvable_sound ZF171.Internal.pa_proves_inconsistency_implies_halting v) href
  exact (to_named_formula (sigma1Halts ZF171.Verification.candidate) v default
    (fun i : Fin 0 => Fin.elim0 i)).mp hp

end ZF171.Logic.NamedPA

namespace ZF171.Logic
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model
open OpenTuring.Arithmetic.Model.BinaryHistory
open OpenTuring.Theory.ZF OpenTuring.SetTheory.Arithmetic

def orearRefutation : OpenTuring.Logic.Membership.Formula :=
  (OmegaPresentation.formulaGraph (n := 0) Fin.elim0 NamedPA.refutationBF).formula

theorem orearRefutation_closed : Closed orearRefutation :=
  (OmegaPresentation.formulaGraph (n := 0) Fin.elim0 NamedPA.refutationBF).bound

theorem internalHalts_of_orear {A : Type} [L_arith.Structure A] {V : Type u} {E : V → V → Prop}
    (I : OmegaPresentation A E) (hA : A ⊨ PA) (M : Model E) (s : Nat → V)
    (h : eval E orearRefutation s) : RunSemantics.InternalHalts E := by
  have hp := (I.formulaGraph_correct NamedPA.refutationBF (n := 0) Fin.elim0 default s
    (fun i => Fin.elim0 i)).mp h
  exact ZF171.Logic.OmegaPresentation.internalHalts_of_sigma1 I hA M (NamedPA.halts_of_refutation hA hp)

end ZF171.Logic
