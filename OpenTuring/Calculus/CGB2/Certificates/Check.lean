/- Bounded check of a beta-coded proof in the base CGB2 calculus. -/
module
public import OpenTuring.Calculus.CGB2.Certificates.Axioms

open OpenTuring.Encoding.Pairing (modelCantor modelCantor_left_le modelCantor_right_le)

@[expose] public section
set_option maxRecDepth 32768

namespace OpenTuring.Calculus.CGB2.Certificates.Formula
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal (cantorDef)

/-- Verify the line at index i. All code and register witnesses have explicit bounds. -/
def lineGraph : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma “a b i. ∃ s <⁺ a, !betaGraph s a b i ∧
    (s = 0 ∨
     (∃ x <⁺ s, ∃ d <⁺ s, ∃ h <⁺ s, !ax16Graph s x d h) ∨
     (∃ d <⁺ s, ∃ h <⁺ s, !ax2Graph s d h) ∨
     (∃ x <⁺ s, ∃ d <⁺ s, ∃ h <⁺ s, !ax5Graph s x d h) ∨
     (∃ x <⁺ s, ∃ d <⁺ s, ∃ h <⁺ s, ∃ u <⁺ d, !ax7Graph s x d h u) ∨
     (∃ x <⁺ s, ∃ d <⁺ s, ∃ h <⁺ s, x ≠ d ∧ x ≠ h ∧ !axGGraph s x d h) ∨
     (∃ j < i, ∃ k < i, ∃ p <⁺ a, ∃ q <⁺ a,
        !betaGraph p a b j ∧ !betaGraph q a b k ∧ !nodeGraph p 4 q s) ∨
     (∃ j < i, ∃ d <⁺ s, ∃ p <⁺ a, !betaGraph p a b j ∧ !nodeGraph s 5 p d))”

/-- The input order is certificate, then concluded formula code. -/
def checkBounded : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma “n p. ∃ len <⁺ n, ∃ payload <⁺ n, !cantorDef n payload len ∧
    ∃ a <⁺ payload, ∃ b <⁺ payload, !cantorDef payload b a ∧
    (∀ i <⁺ len, !lineGraph a b i) ∧ !betaGraph p a b len”

def check : 𝚫ᴬ₁.Semisentence 2 := checkBounded.ofZero _

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem check_proper : check.ProperOn V := by
  intro e
  rfl

noncomputable def validLine (a b i : V) : Prop :=
  let s := beta a b i
  s = 0 ∨
  (∃ x ≤ s, ∃ d ≤ s, ∃ h ≤ s, s = ax16 x d h) ∨
  (∃ d ≤ s, ∃ h ≤ s, s = ax2 d h) ∨
  (∃ x ≤ s, ∃ d ≤ s, ∃ h ≤ s, s = ax5 x d h) ∨
  (∃ x ≤ s, ∃ d ≤ s, ∃ h ≤ s, ∃ u ≤ d, s = ax7 x d h u) ∨
  (∃ x ≤ s, ∃ d ≤ s, ∃ h ≤ s, x ≠ d ∧ x ≠ h ∧ s = axG x d h) ∨
  (∃ j < i, ∃ k < i, beta a b j = node 4 (beta a b k) s) ∨
  (∃ j < i, ∃ d ≤ s, s = node 5 (beta a b j) d)

theorem lineGraph_eval (a b i : V) : lineGraph.val.Evalb ![a,b,i] ↔ validLine a b i := by
  have mp (j k : V) :
      (node 4 (beta a b k) (beta a b i) ≤ a ∧ node 4 (beta a b k) (beta a b i) = beta a b j) ↔
        beta a b j = node 4 (beta a b k) (beta a b i) :=
    ⟨fun h => h.2.symm, fun h => ⟨h ▸ beta_le a b j, h.symm⟩⟩
  simp [lineGraph, validLine, mp, Semiformula.eval_substs, Matrix.comp_vecCons', Function.comp_def,
    betaGraph_eval_vector, ax16Graph_eval_vector, ax2Graph_eval_vector, ax5Graph_eval_vector, ax7Graph_eval_vector,
    axGGraph_eval_vector, nodeGraph_eval_vector, val_numeral_empty, beta_le]

lemma lineGraph_eval_vector (v : Fin 3 → V) :
    lineGraph.val.Eval v Empty.elim ↔ validLine (v 0) (v 1) (v 2) := by
  conv_lhs => rw [Matrix.fun_eq_vec_three v]
  exact lineGraph_eval _ _ _

noncomputable def certified (n p : V) : Prop :=
  ∃ len payload a b, n = modelCantor payload len ∧ payload = modelCantor b a ∧
    (∀ i ≤ len, validLine a b i) ∧ p = beta a b len

theorem check_eval (n p : V) : check.val.Evalb ![n,p] ↔ certified n p := by
  simp [check, checkBounded, certified, Semiformula.eval_substs, Matrix.comp_vecCons', Function.comp_def,
    cantor_modelCantor, lineGraph_eval_vector, betaGraph_eval_vector]
  constructor
  · rintro ⟨len, _, a, b, _, outer, _, _, lines, finish⟩
    exact ⟨len, a, b, outer, lines, finish⟩
  · rintro ⟨len, a, b, rfl, lines, finish⟩
    exact ⟨len, modelCantor_right_le _ _, a, b, modelCantor_left_le _ _, rfl,
      modelCantor_right_le _ _, modelCantor_left_le _ _, lines, finish⟩

end OpenTuring.Calculus.CGB2.Certificates.Formula
