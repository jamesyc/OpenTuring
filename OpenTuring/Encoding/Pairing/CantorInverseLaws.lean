module
public import OpenTuring.Encoding.Pairing.CantorGraph
public import OpenTuring.Encoding.Pairing.CantorBijection
public import Mathlib.Tactic.Ring

open OpenTuring.Encoding.Pairing (exactCantorGraph exactCantorGraph_total modelCantor modelCantor_equation modelCantor_unique)
@[expose] public section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace OpenTuring.Encoding.Pairing
open OpenTuring.Arithmetic.Definability
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance modelCantor_defined : 𝚺ᴬ₁.DefinedFunction₂ (modelCantor (M := M)) exactCantorGraph := .mk (by
 intro v
 have hv : (v 0 :> ![v 1, v 2]) = v := (Matrix.fun_eq_vec_three v).symm
 change exactCantorGraph.val.Evalb v ↔ v 0=modelCantor (v 1) (v 2)
 simpa only [hv,modelCantor] using graphValue_spec exactCantorGraph exactCantorGraph_total (v 0) ![v 1,v 2])
instance modelCantor_definable : 𝚺ᴬ₁.DefinableFunction₂ (modelCantor (M := M)) := modelCantor_defined.to_definable

lemma modelCantor_zero : modelCantor (0:M) 0=0 := by
  simpa only [← cantor_eq_modelCantor] using (OpenTuring.Internal.cantor_zero (V := M))

lemma modelCantor_next_diagonal (x b : M) :
    modelCantor x (b+1)=modelCantor (x+1) b+1 := by
  simpa only [← cantor_eq_modelCantor] using OpenTuring.Internal.cantor_next x b

lemma modelCantor_next_axis (b : M) : modelCantor (b+1) 0=modelCantor 0 b+1 := by
  simpa only [← cantor_eq_modelCantor] using OpenTuring.Internal.cantor_wrap b

lemma modelCantor_surjective (n : M) : ∃ a b, modelCantor a b=n := by
  simpa only [← cantor_eq_modelCantor] using OpenTuring.Internal.cantor_surjective n

lemma triangular_next (s : M) :
    (s+1)*((s+1)+1)=s*(s+1)+2*s+2 := by
  ring

lemma modelCantor_sum_lt (a b c d : M) (h : a+b<c+d) :
    modelCantor a b<modelCantor c d := by
  simpa only [← cantor_eq_modelCantor] using OpenTuring.Internal.cantor_diagonal_lt a b c d h

lemma modelCantor_injective {a b c d : M} (h : modelCantor a b=modelCantor c d) :
    a=c ∧ b=d :=
  OpenTuring.Internal.cantor_injective (by simpa only [← cantor_eq_modelCantor] using h)

end OpenTuring.Encoding.Pairing
