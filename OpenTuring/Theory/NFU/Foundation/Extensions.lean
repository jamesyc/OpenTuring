module
public import OpenTuring.Theory.NFU.Foundation.Syntax
public import OpenTuring.Logic.Membership.ScopedFormula
public import Foundation.FirstOrder.Tarski.Eq

/-! Add a closed membership-language sentence to any theory over the NFU
signature. The membership fragment and its semantics are reused unchanged;
the construction does not choose a base axiom set or an extra set principle. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation
open FFL FFL.FirstOrder

def membershipSentence (p : OpenTuring.Logic.Membership.Sentence) : Sentence language :=
  ofFormula (NFU.Formula.ofMembership p.formula)
    ((NFU.Formula.bound_ofMembership p.formula 0).mpr p.bound)

def adjoinMembership (base : FFL.FirstOrder.Theory language)
    (p : OpenTuring.Logic.Membership.Sentence) : FFL.FirstOrder.Theory language :=
  insert (membershipSentence p) base

variable {V : Type u} [Nonempty V] [ambient : Tarski.Structure language V]
variable [Tarski.Structure.Eq language V]

theorem membershipSentence_models (p : OpenTuring.Logic.Membership.Sentence) (env : Nat → V) :
    V↓[language] ⊧ membershipSentence p ↔
      OpenTuring.Logic.Membership.eval (membership ambient) p.formula env := by
  have emptyEnv : (fun i : Fin 0 => env i.val) = ![] := funext fun i => Fin.elim0 i
  have translated := (ofFormula_eval (NFU.Formula.ofMembership p.formula)
    ((NFU.Formula.bound_ofMembership p.formula 0).mpr p.bound) env).trans
      (NFU.Formula.eval_ofMembership (setPredicate ambient) (membership ambient) p.formula env)
  simpa only [membershipSentence,models_iff,Semiformula.Realize,Semiformula.Eval,Semiformula.Evalb,emptyEnv]
    using translated

theorem models_adjoinMembership_iff (base : FFL.FirstOrder.Theory language)
    (p : OpenTuring.Logic.Membership.Sentence) (env : Nat → V) :
    V↓[language] ⊧* adjoinMembership base p ↔
      V↓[language] ⊧* base ∧ OpenTuring.Logic.Membership.eval (membership ambient) p.formula env := by
  constructor
  · intro valid
    refine ⟨⟨fun _ member => valid.models _ (Set.mem_insert_of_mem _ member)⟩,?_⟩
    exact (membershipSentence_models p env).mp (valid.models _ (Set.mem_insert _ _))
  · rintro ⟨valid,extra⟩
    refine ⟨?_⟩
    intro sentence member
    rcases member with same | old
    · subst sentence
      exact (membershipSentence_models p env).mpr extra
    · exact valid.models _ old

end OpenTuring.Theory.NFU.Foundation
