module
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Functions

/-! # Evaluation of internal terms in a definable algebra

Bound variables read an internally coded vector. Every free parameter receives
one chosen default value. Function nodes use a supplied arithmetic algebra on
the arity, the numeric symbol code, and the recursively evaluated argument
vector. The existing Foundation term recursor provides totality and a fixed
arithmetic graph, including for nonstandard well-formed term codes.
-/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalTermEvaluation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable (V : Type*) [ORingStructure V]

/-- An arithmetic graph for a total, arity-aware operation on coded vectors. -/
structure Algebra where
  operation : V → V → V → V
  graph : 𝚺ᴬ₁.Semisentence 4
  defined : 𝚺ᴬ₁-Function₃ operation via graph

variable {V} [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

namespace Algebra

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem lookupArgumentPermutation (graph : 𝚺ᴬ₁.Semisentence 3) (lookup : V → V → V)
    (defined : 𝚺ᴬ₁-Function₂ lookup via graph) :
    𝚺ᴬ₁.DefinedFunction (fun v : Fin 3 → V => lookup (v 1) (v 0))
      (.mkSigma “y z bounds default. !graph y bounds z”) := .mk fun v => by
  simp only [Bounding.HierarchySymbol.Semiformula.val_mkSigma,Semiformula.eval_substs]
  exact defined.iff

def blueprint (graph : 𝚺ᴬ₁.Semisentence 4) : Language.TermRec.Blueprint 2 where
  bvar := .mkSigma “y z bounds default. !nthDef y bounds z”
  fvar := .mkSigma “y x bounds default. y = default”
  func := .mkSigma “y k symbol original values bounds default. !graph y k symbol values”

noncomputable def construction (algebra : Algebra V) :
    Language.TermRec.Construction V (blueprint algebra.graph) where
  bvar parameters z := (parameters 0).[z]
  fvar parameters _ := parameters 1
  func _ k symbol _ values := algebra.operation k symbol values
  bvar_defined := lookupArgumentPermutation nthDef nth nth_defined
  fvar_defined := .mk fun v => by simp [blueprint]
  func_defined := .mk fun v => by simp [blueprint,algebra.defined.iff]

variable (L) (algebra : Algebra V)

noncomputable def eval (bounds default t : V) : V :=
  algebra.construction.result L ![bounds,default] t

noncomputable def evalVec (count bounds default ts : V) : V :=
  algebra.construction.resultVec L ![bounds,default] count ts

noncomputable def evalGraph : 𝚺ᴬ₁.Semisentence 4 :=
  ((blueprint algebra.graph).result L).rew (Rew.subst ![#0,#3,#1,#2])

noncomputable def evalVecGraph : 𝚺ᴬ₁.Semisentence 5 :=
  ((blueprint algebra.graph).resultVec L).rew (Rew.subst ![#0,#1,#4,#2,#3])

instance eval_defined : 𝚺ᴬ₁-Function₃ (algebra.eval L) via algebra.evalGraph L :=
  .mk fun v => by
    simpa [evalGraph,eval,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]
      using (algebra.construction.result_defined (L := L)).defined ![v 0,v 3,v 1,v 2]

instance eval_definable : 𝚺ᴬ₁-Function₃ (algebra.eval L) :=
  (algebra.eval_defined L).to_definable

instance eval_definable' (Γ n) : Γᴬ_[n+1]-Function₃ (algebra.eval L) :=
  (algebra.eval_definable L).of_sigmaOne

instance evalVec_defined : 𝚺ᴬ₁-Function₄ (algebra.evalVec L) via algebra.evalVecGraph L :=
  .mk fun v => by
    simpa [evalVecGraph,evalVec,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]
      using (algebra.construction.resultVec_defined (L := L)).defined ![v 0,v 1,v 4,v 2,v 3]

instance evalVec_definable : 𝚺ᴬ₁-Function₄ (algebra.evalVec L) :=
  (algebra.evalVec_defined L).to_definable

instance evalVec_definable' (Γ n) : Γᴬ_[n+1]-Function₄ (algebra.evalVec L) :=
  (algebra.evalVec_definable L).of_sigmaOne

variable {L}

@[simp] theorem eval_bvar (bounds default z : V) : algebra.eval L bounds default ^#z = bounds.[z] := by
  simp [eval,construction]

@[simp] theorem eval_fvar (bounds default x : V) : algebra.eval L bounds default ^&x = default := by
  simp [eval,construction]

theorem eval_func (bounds default : V) {k symbol ts : V}
    (function : L.IsFunc k symbol) (formed : IsUTermVec L k ts) :
    algebra.eval L bounds default (^func k symbol ts) =
      algebra.operation k symbol (algebra.evalVec L k bounds default ts) := by
  simp [eval,evalVec,construction,function,formed]

@[simp] theorem length_evalVec {count ts : V} (formed : IsUTermVec L count ts)
    (bounds default : V) : len (algebra.evalVec L count bounds default ts) = count :=
  algebra.construction.resultVec_lh L _ formed

theorem nth_evalVec {count ts i : V} (formed : IsUTermVec L count ts) (within : i < count)
    (bounds default : V) :
    (algebra.evalVec L count bounds default ts).[i] = algebra.eval L bounds default ts.[i] :=
  algebra.construction.nth_resultVec L _ formed within

@[simp] theorem evalVec_nil (bounds default : V) : algebra.evalVec L 0 bounds default 0 = 0 :=
  algebra.construction.resultVec_nil L _

theorem evalVec_cons {count t ts : V} (head : IsUTerm L t) (tail : IsUTermVec L count ts)
    (bounds default : V) :
    algebra.evalVec L (count+1) bounds default (t ∷ ts) =
      algebra.eval L bounds default t ∷ algebra.evalVec L count bounds default ts :=
  algebra.construction.resultVec_cons L _ tail head

end Algebra
end OpenTuring.FirstOrder.InternalTermEvaluation
