module
public import OpenTuring.FirstOrder.InternalTermIteration
public import OpenTuring.FirstOrder.ClosedQuotation
public import OpenTuring.FirstOrder.ProofInternalization.FiniteTemplate
public import OpenTuring.Arithmetic.MatrixCode

/-! Uniform internal proofs for iterated term transformations.
A fixed proved preservation law can be iterated an arbitrary number of
times in any IΣ₁ model. The induction is the model's Σ₁ induction applied
to its proof checker, not induction on an external natural number. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalTermIteration
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {L : Language} [L.DecidableEq] [L.Encodable] [L.LORDefinable]

/-- Apply each fixed unary template to the corresponding bound variable. -/
def preservationBody {n : Nat} (templates : Fin n → ClosedSemiterm L 1)
    (relation : Semisentence L n) : Semisentence L n :=
  (relation ⇜ fun i => Rew.subst ![#i] (templates i)) 🡘 relation

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {T : FFL.FirstOrder.Theory L} [T.Δ₁]

theorem preservation_instance {n : Nat} (templates : Fin n → ClosedSemiterm L 1)
    (relation : Semisentence L n) (proof : T.Proof (∀¹* preservationBody templates relation))
    (arity : n ≤ 4) (arguments : Fin n → Bootstrapping.Term V L) :
    T.internalize V ⊢
      (⌜relation⌝ : Bootstrapping.Semiformula V L n).subst
        (fun i => (⌜templates i⌝ : Bootstrapping.Semiterm V L 1).subst ![arguments i]) 🡘
      (⌜relation⌝ : Bootstrapping.Semiformula V L n).subst arguments := by
  refine ⟨?_⟩
  have result := OpenTuring.FirstOrder.ProofInternalization.finiteTemplate
    (preservationBody templates relation) proof arguments arity
  have vector_same :
      ((Bootstrapping.Semiterm.subst arguments)⨟
        fun i => (⌜Rew.subst ![#i] (templates i)⌝ : Bootstrapping.Semiterm V L n)) =
      (fun i => (⌜templates i⌝ : Bootstrapping.Semiterm V L 1).subst ![arguments i]) := by
    funext i
    change (⌜Rew.subst ![#i] (templates i)⌝ : Bootstrapping.Semiterm V L n).subst arguments = _
    rw [ClosedQuotation.term_subst,Bootstrapping.Semiterm.substs_substs]
    congr 1
    funext j
    simp
  simpa only [preservationBody,LCWQIsoGödelQuote.iff,ClosedQuotation.formula_subst,
    Bootstrapping.Semiformula.substs_imply,Bootstrapping.Semiformula.substs_substs,
    vector_same] using result

/-- Internal proofs of a preserved relation after any internal number of
iterations. Each template is fixed, but the input term codes and the
iteration count are arbitrary elements of the arithmetic model. -/
theorem preservation_iterate {n : Nat} (templates : Fin n → ClosedSemiterm L 1)
    (relation : Semisentence L n) (proof : T.Proof (∀¹* preservationBody templates relation))
    (arity : n ≤ 4) (arguments : Fin n → Bootstrapping.Term V L) (count : V) :
    T.internalize V ⊢
      (⌜relation⌝ : Bootstrapping.Semiformula V L n).subst
        (fun i => typed count ⌜templates i⌝ (arguments i)) 🡘
      (⌜relation⌝ : Bootstrapping.Semiformula V L n).subst arguments := by
  have vector_defined : 𝚺ᴬ₁-Function₁ (fun count : V =>
      Bootstrapping.SemitermVec.val (fun i => typed count ⌜templates i⌝ (arguments i))) := by
    apply OpenTuring.Arithmetic.MatrixCode.definable
    intro i
    change 𝚺ᴬ₁-Function₁ (fun count : V =>
      iterate L count (⌜templates i⌝ : Bootstrapping.Semiterm V L 1).val (arguments i).val)
    definability
  induction count using ISigma1.sigma1_succ_induction
  · simp only [tprovable_iff_provable,Bootstrapping.Semiformula.val_iff,
      Bootstrapping.Semiformula.val_substs]
    definability
  case zero => simp
  case succ count ih =>
    simp only [typed_succ]
    exact Entailment.E_trans
      (preservation_instance templates relation proof arity
        (fun i => typed count ⌜templates i⌝ (arguments i))) ih

end OpenTuring.FirstOrder.InternalTermIteration
