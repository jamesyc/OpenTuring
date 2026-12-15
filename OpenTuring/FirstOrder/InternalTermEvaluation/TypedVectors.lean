module
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Typed

/-! A well-formed internal vector of fixed standard arity is exactly the
code of a typed tuple. Its term entries may be nonstandard. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalTermEvaluation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

theorem typed_vector {arity scope : Nat} {code : V}
    (formed : IsSemitermVec L (arity : V) (scope : V) code) :
    ∃ terms : Bootstrapping.SemitermVec V L arity scope, terms.val = code := by
  induction arity generalizing code with
  | zero =>
    have zero : code = 0 := len_zero_iff_eq_nil.mp (by simpa using formed.lh)
    exact ⟨![],by simpa using zero.symm⟩
  | succ arity ih =>
    rcases nil_or_adjoin code with rfl | ⟨first,rest,rfl⟩
    · have impossible := formed.lh
      simp at impossible
    · have head : IsSemiterm L (scope : V) first := by
        simpa using formed.nth (show (0 : V) < ((arity+1 : Nat) : V) by simp)
      have tail : IsSemitermVec L (arity : V) (scope : V) rest := by
        apply IsSemitermVec.iff.mpr
        refine ⟨by simpa using formed.lh,?_⟩
        intro i within
        simpa using formed.nth (show i+1 < ((arity+1 : Nat) : V) by simpa using within)
      obtain ⟨terms,rfl⟩ := ih tail
      exact ⟨⟨first,head⟩ :> terms,rfl⟩

end OpenTuring.FirstOrder.InternalTermEvaluation
