module
public import OpenTuring.Arithmetic.SigmaTranslation
public import OpenTuring.SetTheory.Arithmetic.Interpretation
public import OpenTuring.SetTheory.Arithmetic.SigmaEvaluation
public import OpenTuring.SetTheory.Omega.ModelStructure


@[expose] public section
open OpenTuring.Arithmetic.Syntax

/-! Relational Σ₁ syntax in a Foundation model of ZF. -/
namespace OpenTuring.OmegaInterpretation

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open OpenTuring.Logic.FirstOrder
open OpenTuring.Logic.Membership (pushValue)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "A" => arithmeticTranslation.Model V
local notation "E" => (fun x y : V => x ∈ y)

/-- Package an internal natural as a point of the interpreted arithmetic model. -/
def pointOfNatObject {x : V} (h : OpenTuring.SetTheory.Arithmetic.NatObject E x) : A :=
  ⟨x,(domain_eval ![x]).mpr ((OpenTuring.SetTheory.Arithmetic.natObject_iff x).mp h)⟩

private theorem term_graph (t : ArithTerm) (env : Nat → A) (out : V) :
    t.graph E (fun i => (env i).val) out ↔ out = (t.value env).val := by
  induction t generalizing out with
  | zero => simpa [ArithTerm.graph, ArithTerm.value] using OpenTuring.SetTheory.Arithmetic.numeral_iff (V := V) 0 out
  | one => simpa [ArithTerm.graph, ArithTerm.value] using OpenTuring.SetTheory.Arithmetic.numeral_iff (V := V) 1 out
  | var i =>
    exact ⟨And.right,fun h => ⟨(OpenTuring.SetTheory.Arithmetic.natObject_iff _).mpr (h.symm ▸ model_mem_omega (env i)),h⟩⟩
  | add a b ha hb =>
    simp only [ArithTerm.graph,ArithTerm.value,ha,hb,exists_eq_left,exists_and_left,
      OpenTuring.SetTheory.Arithmetic.add_iff,val_add,model_mem_omega,true_and]
  | mul a b ha hb =>
    simp only [ArithTerm.graph,ArithTerm.value,ha,hb,exists_eq_left,exists_and_left,
      OpenTuring.SetTheory.Arithmetic.mul_iff,val_mul,model_mem_omega,true_and]

/-- Relational evaluation over the set domain agrees with evaluation in its
interpreted arithmetic, including for model naturals outside the standard cut. -/
theorem sigma_internal_eval (p : SigmaFormula) (env : Nat → A) :
    p.internalEval E (fun i => (env i).val) ↔ p.value env := by
  have push (x : A) (s : Nat → A) :
      pushValue (fun i => (s i).val) x.val = (fun i => (pushValue s x i).val) := by
    funext i
    cases i <;> rfl
  induction p generalizing env with
  | atom a b eq pos =>
    simp only [SigmaFormula.internalEval,SigmaFormula.value,term_graph,exists_eq_left,exists_and_left]
    have equal : (a.value env).val = (b.value env).val ↔ a.value env = b.value env :=
      OpenTuring.FirstOrder.DirectTranslation.Model.val_inj_iff
    cases eq <;> cases pos
    · exact not_congr (lt_iff_mem _ _).symm
    · exact (lt_iff_mem _ _).symm
    · exact not_congr equal
    · exact equal
  | conj _ _ hp hq => exact and_congr (hp env) (hq env)
  | disj _ _ hp hq => exact or_congr (hp env) (hq env)
  | exists_ p hp =>
    constructor
    · rintro ⟨x,natural,truth⟩
      let point := pointOfNatObject natural
      refine ⟨point,(hp (pushValue env point)).mp ?_⟩
      rwa [← push]
    · rintro ⟨x,truth⟩
      refine ⟨x.val,(OpenTuring.SetTheory.Arithmetic.natObject_iff _).mpr (model_mem_omega x),?_⟩
      rw [push]
      exact (hp _).mpr truth
  | forallLt bound p hp =>
    simp only [SigmaFormula.internalEval,SigmaFormula.value,term_graph,exists_eq_left]
    constructor
    · intro truth x less
      have reads := truth x.val (OpenTuring.SetTheory.Arithmetic.natObject_iff _ |>.mpr (model_mem_omega x))
        ((lt_iff_mem _ _).mp less)
      rw [push] at reads
      exact (hp _).mp reads
    · intro truth x natural less
      let point := pointOfNatObject natural
      change p.internalEval E (pushValue (fun i => (env i).val) point.val)
      rw [push]
      exact (hp _).mpr (truth point ((lt_iff_mem _ _).mpr less))

theorem compileSigma_internal_eval {n : Nat} (φ : ArithmeticSemisentence n)
    (h : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) (env : Nat → A) :
    (compileSigma φ h).internalEval E (fun i => (env i).val) ↔ φ.Evalb (fun i => env i.val) :=
  (sigma_internal_eval _ env).trans ((compileSigma_correct φ h).2 A env).symm

end OpenTuring.OmegaInterpretation
