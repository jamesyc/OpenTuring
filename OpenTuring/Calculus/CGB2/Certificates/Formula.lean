/- The certificate format is adapted from Cryptids CProofArith (Apache 2.0). -/
module
public import OpenTuring.Encoding.Pairing.CantorGraph
public import OpenTuring.Encoding.Pairing.CantorInverseLaws
public import OpenTuring.Arithmetic.NativePA.Model
public import OpenTuring.ClassicalProof.Arithmetic.Internal.ModelBridge
public import OpenTuring.ClassicalProof.Arithmetic.CertificateVerification

open OpenTuring.Encoding.Pairing (modelCantor modelCantor_defined modelCantor_left_le modelCantor_right_le modelCantor_unique)

@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

namespace OpenTuring.Calculus.CGB2.Certificates.Formula
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal (cantorDef)

def nodeGraph : 𝚺ᴬ₀.Semisentence 4 :=
  .mkSigma “z t a b. ∃ c <⁺ z, !cantorDef c a b ∧ z = 4 * c + t”

def betaGraph : 𝚺ᴬ₀.Semisentence 4 :=
  .mkSigma “z a b i. !remDef z a ((i + 1) * b + 1)”

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def node (t a b : V) : V := 4 * modelCantor a b + t

lemma cantor_le_node (t a b : V) : modelCantor a b ≤ node t a b :=
  le_trans (le_mul_of_one_le_left (by simp : (0 : V) ≤ modelCantor a b) (by simp : (1 : V) ≤ 4)) (by simp [node])

lemma node_left_le (t a b : V) : a ≤ node t a b :=
  le_trans (modelCantor_left_le _ _) (cantor_le_node _ _ _)

lemma node_right_le (t a b : V) : b ≤ node t a b :=
  le_trans (modelCantor_right_le _ _) (cantor_le_node _ _ _)

lemma modelCantor_eval (p a b : V) : cantorDef.val.Evalb ![p,a,b] ↔ p = modelCantor a b :=
  (modelCantor_defined (M := V)).iff

lemma cantor_modelCantor (a b : V) : OpenTuring.Internal.cantor a b = modelCantor a b :=
  modelCantor_unique a b _ (OpenTuring.Internal.two_mul_cantor a b)

lemma nodeGraph_eval (z t a b : V) :
    nodeGraph.val.Evalb ![z,t,a,b] ↔ z = node t a b := by
  simp [nodeGraph, cantor_modelCantor]
  constructor
  · exact fun h => h.2
  · rintro rfl
    exact ⟨cantor_le_node _ _ _, rfl⟩

noncomputable def beta (a b i : V) : V := a % ((i + 1) * b + 1)

lemma beta_le (a b i : V) : beta a b i ≤ a := mod_le a _

lemma betaGraph_eval (z a b i : V) :
    betaGraph.val.Evalb ![z,a,b,i] ↔ z = beta a b i := by
  simp [betaGraph, beta, rem_defined.iff]

lemma nodeGraph_eval_vector (v : Fin 4 → V) :
    nodeGraph.val.Eval v Empty.elim ↔ v 0 = node (v 1) (v 2) (v 3) := by
  conv_lhs => rw [Matrix.fun_eq_vec_four v]
  exact nodeGraph_eval _ _ _ _

lemma betaGraph_eval_vector (v : Fin 4 → V) :
    betaGraph.val.Eval v Empty.elim ↔ v 0 = beta (v 1) (v 2) (v 3) := by
  conv_lhs => rw [Matrix.fun_eq_vec_four v]
  exact betaGraph_eval _ _ _ _

lemma val_numeral_empty (n : Nat) (v : Fin 0 → V) :
    (Semiterm.Operator.numeral ℒₒᵣ n).val v = (n : V) := by
  rw [Matrix.empty_eq v, Tarski.Structure.numeral_eq_numeral, numeral_eq_natCast]

end OpenTuring.Calculus.CGB2.Certificates.Formula
