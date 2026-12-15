module
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Functions

/-! # Internally finite substitutions for free parameters

An environment supplies a finite vector of terms, followed by an increasing
sequence of free variables. Its vector length, offset, and input terms are all
internal arithmetic values. Bound variables are preserved.
-/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalFreeSubstitution
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

noncomputable def assign (values offset x : V) : V :=
  if x < len values then values.[x] else ^&(x - len values + offset)

def assignGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y values offset x. ∃ length, !lenDef length values ∧
    ((x < length ∧ !nthDef y values x) ∨
      (length ≤ x ∧ ∃ remainder, !subDef remainder x length ∧ !qqFvarDef y (remainder + offset)))”

instance assign_defined : 𝚺ᴬ₁-Function₃ (assign : V → V → V → V) via assignGraph :=
  .mk fun v => by
    simp only [assignGraph]
    simp only [assign]
    split_ifs with small
    · change v 3 < len (v 1) at small
      simp [small,not_le_of_gt small]
    · change ¬v 3 < len (v 1) at small
      simp [small,le_of_not_gt small]

instance assign_definable : 𝚺ᴬ₁-Function₃ (assign : V → V → V → V) :=
  assign_defined.to_definable

instance assign_definable' (Γ n) : Γᴬ_[n+1]-Function₃ (assign : V → V → V → V) :=
  assign_definable.of_sigmaOne

theorem assign_term {values : V} (formed : IsTermVec L (len values) values)
    (offset x : V) : IsTerm L (assign values offset x) := by
  unfold assign
  split_ifs with small
  · exact formed.nth small
  · simp

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem assignmentArgumentPermutation (formula : 𝚺ᴬ₁.Semisentence 4)
    (f : V → V → V → V) (defined : 𝚺ᴬ₁-Function₃ f via formula) :
    𝚺ᴬ₁.DefinedFunction (fun v : Fin 3 → V => f (v 1) (v 2) (v 0))
      (.mkSigma “y x values offset. !formula y values offset x”) := .mk fun v => by
  simp only [Bounding.HierarchySymbol.Semiformula.val_mkSigma,Semiformula.eval_substs]
  exact defined.iff

namespace Terms

def blueprint : Language.TermRec.Blueprint 2 where
  bvar := .mkSigma “y z values offset. !qqBvarDef y z”
  fvar := .mkSigma “y x values offset. !assignGraph y values offset x”
  func := .mkSigma “y k f original transformed values offset. !qqFuncDef y k f transformed”

noncomputable def construction : Language.TermRec.Construction V blueprint where
  bvar _ z := ^#z
  fvar parameter x := assign (parameter 0) (parameter 1) x
  func _ k f _ transformed := ^func k f transformed
  bvar_defined := .mk fun v => by simp [blueprint]
  fvar_defined := assignmentArgumentPermutation assignGraph assign assign_defined
  func_defined := .mk fun v => by simp [blueprint]

end Terms

variable (L) in
noncomputable def term (values offset t : V) : V :=
  Terms.construction.result L ![values,offset] t

variable (L) in
noncomputable def terms (count values offset ts : V) : V :=
  Terms.construction.resultVec L ![values,offset] count ts

variable (L) in
noncomputable def termGraph : 𝚺ᴬ₁.Semisentence 4 :=
  (Terms.blueprint.result L).rew (Rew.subst ![#0,#3,#1,#2])

variable (L) in
noncomputable def termsGraph : 𝚺ᴬ₁.Semisentence 5 :=
  (Terms.blueprint.resultVec L).rew (Rew.subst ![#0,#1,#4,#2,#3])

instance term_defined : 𝚺ᴬ₁-Function₃ (term L : V → V → V → V) via termGraph L :=
  .mk fun v => by
    simpa [termGraph,term,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]
      using (Terms.construction.result_defined (L := L)).defined ![v 0,v 3,v 1,v 2]

instance term_definable : 𝚺ᴬ₁-Function₃ (term L : V → V → V → V) :=
  term_defined.to_definable

instance term_definable' (Γ n) : Γᴬ_[n+1]-Function₃ (term L : V → V → V → V) :=
  term_definable.of_sigmaOne

instance terms_defined : 𝚺ᴬ₁-Function₄ (terms L : V → V → V → V → V) via termsGraph L :=
  .mk fun v => by
    simpa [termsGraph,terms,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]
      using (Terms.construction.resultVec_defined (L := L)).defined ![v 0,v 1,v 4,v 2,v 3]

instance terms_definable : 𝚺ᴬ₁-Function₄ (terms L : V → V → V → V → V) :=
  terms_defined.to_definable

instance terms_definable' (Γ n) : Γᴬ_[n+1]-Function₄ (terms L : V → V → V → V → V) :=
  terms_definable.of_sigmaOne

@[simp] theorem term_bvar (values offset z : V) : term L values offset ^#z = ^#z := by
  simp [term,Terms.construction]

@[simp] theorem term_fvar (values offset x : V) : term L values offset ^&x = assign values offset x := by
  simp [term,Terms.construction]

theorem term_func (values offset : V) {k f ts : V}
    (symbol : L.IsFunc k f) (formed : IsUTermVec L k ts) :
    term L values offset (^func k f ts) = ^func k f (terms L k values offset ts) := by
  simp [term,terms,Terms.construction,symbol,formed]

@[simp] theorem length_terms {count ts : V} (formed : IsUTermVec L count ts)
    (values offset : V) : len (terms L count values offset ts) = count :=
  Terms.construction.resultVec_lh L _ formed

theorem nth_terms {count ts i : V} (formed : IsUTermVec L count ts) (within : i < count)
    (values offset : V) : (terms L count values offset ts).[i] = term L values offset ts.[i] :=
  Terms.construction.nth_resultVec L _ formed within

@[simp] theorem terms_nil (values offset : V) : terms L 0 values offset 0 = 0 :=
  Terms.construction.resultVec_nil L _

theorem terms_cons {count t ts : V} (head : IsUTerm L t) (tail : IsUTermVec L count ts)
    (values offset : V) :
    terms L (count+1) values offset (t ∷ ts) = term L values offset t ∷ terms L count values offset ts :=
  Terms.construction.resultVec_cons L _ tail head

theorem term_valid {values scope t : V} (environment : IsTermVec L (len values) values)
    (offset : V) (formed : IsSemiterm L scope t) : IsSemiterm L scope (term L values offset t) := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t formed
  · definability
  · intro z within
    simpa using within
  · intro x
    rw [term_fvar]
    have closed := assign_term environment offset x
    exact ⟨closed.isUTerm,le_trans closed.bv (by simp)⟩
  · intro k f ts symbol args ih
    rw [term_func _ _ symbol args.isUTerm]
    apply IsSemiterm.func.mpr ⟨symbol,?_⟩
    apply IsSemitermVec.iff.mpr
    exact ⟨length_terms args.isUTerm _ _,fun i within => by
      rw [nth_terms args.isUTerm within]
      exact ih i within⟩

theorem terms_valid {values count scope ts : V} (environment : IsTermVec L (len values) values)
    (offset : V) (formed : IsSemitermVec L count scope ts) :
    IsSemitermVec L count scope (terms L count values offset ts) := by
  apply IsSemitermVec.iff.mpr
  exact ⟨length_terms formed.isUTerm _ _,fun i within => by
    rw [nth_terms formed.isUTerm within]
    exact term_valid environment offset (formed.nth within)⟩

end OpenTuring.FirstOrder.InternalFreeSubstitution
