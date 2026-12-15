module
public import OpenTuring.FirstOrder.ClosedQuotation

/-! Small substitutions whose template and arguments are internal codes. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalTermTemplates
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {L : Language} [L.Encodable] [L.LORDefinable]

noncomputable def unaryGraph (L : Language) [L.Encodable] [L.LORDefinable] : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma “y template x. ∃ vector, !adjoinDef vector x 0 ∧ !(termSubstGraph L) y vector template”

noncomputable def binaryGraph (L : Language) [L.Encodable] [L.LORDefinable] : 𝚺ᴬ₁.Semisentence 4 :=
  .mkSigma “y template x z. ∃ tail, !adjoinDef tail z 0 ∧ ∃ vector, !adjoinDef vector x tail ∧
    !(termSubstGraph L) y vector template”

variable {V : Type u} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def unary (L : Language) [L.Encodable] [L.LORDefinable] (template x : V) : V :=
  termSubst L (x ∷ 0) template

noncomputable def binary (L : Language) [L.Encodable] [L.LORDefinable] (template x y : V) : V :=
  termSubst L (x ∷ y ∷ 0) template

instance unary_defined : 𝚺ᴬ₁-Function₂ (unary L : V → V → V) via unaryGraph L :=
  .mk fun v => by simp [unaryGraph,unary,termSubst.defined.iff]

instance unary_definable : 𝚺ᴬ₁-Function₂ (unary L : V → V → V) := unary_defined.to_definable
instance unary_definable' (Γ k) : Γᴬ_[k+1]-Function₂ (unary L : V → V → V) :=
  unary_definable.of_sigmaOne

instance binary_defined : 𝚺ᴬ₁-Function₃ (binary L : V → V → V → V) via binaryGraph L :=
  .mk fun v => by simp [binaryGraph,binary,termSubst.defined.iff]

instance binary_definable : 𝚺ᴬ₁-Function₃ (binary L : V → V → V → V) := binary_defined.to_definable
instance binary_definable' (Γ k) : Γᴬ_[k+1]-Function₃ (binary L : V → V → V → V) :=
  binary_definable.of_sigmaOne

theorem unary_isSemiterm {scope template x : V} (template_valid : IsSemiterm L 1 template)
    (valid : IsSemiterm L scope x) : IsSemiterm L scope (unary L template x) := by
  have vector_valid : IsSemitermVec L 1 scope (x ∷ 0) := by simpa using valid
  exact vector_valid.termSubst template_valid

theorem binary_isSemiterm {scope template x y : V} (template_valid : IsSemiterm L 2 template)
    (x_valid : IsSemiterm L scope x) (y_valid : IsSemiterm L scope y) :
    IsSemiterm L scope (binary L template x y) := by
  have vector_valid : IsSemitermVec L 2 scope (x ∷ y ∷ 0) := by simp [x_valid,y_valid]
  exact vector_valid.termSubst template_valid

theorem weaken {scope larger term : V} (valid : IsSemiterm L scope term) (bound : scope ≤ larger) :
    IsSemiterm L larger term := ⟨valid.isUTerm,le_trans valid.bv bound⟩

noncomputable def code {n : Nat} (template : ClosedSemiterm L n) : Nat := Encodable.encode template

theorem code_eq_quote {n : Nat} (template : ClosedSemiterm L n) :
    (code template : V) = (⌜template⌝ : V) :=
  (FFL.FirstOrder.Semiterm.empty_quote_eq_encode template).symm

theorem code_isSemiterm {n : Nat} (template : ClosedSemiterm L n) :
    IsSemiterm L (n : V) (code template : V) := by
  rw [code_eq_quote,FFL.FirstOrder.Semiterm.empty_quote_eq]
  exact Bootstrapping.Semiterm.isSemiterm _

theorem closed_code_isSemiterm (template : ClosedSemiterm L 0) (scope : V) :
    IsSemiterm L scope (code template : V) :=
  weaken (by simpa using code_isSemiterm (V := V) template) (by simp)

end OpenTuring.FirstOrder.InternalTermTemplates
