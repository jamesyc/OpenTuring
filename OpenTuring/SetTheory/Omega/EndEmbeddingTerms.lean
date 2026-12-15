module
public import OpenTuring.SetTheory.Omega.EndEmbedding
public import OpenTuring.SetTheory.Omega.PeanoMinus

/-! Public polynomial-term transport along a membership end embedding.
The arithmetic equivalence is the actual equivalence of the two full omega
domains. Induction is over the fixed external term syntax, never over a
possibly nonstandard numeric assignment. -/
@[expose] public section
namespace OpenTuring.SetTheory.MembershipEndEmbedding
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder (DirectTranslation)
open OpenTuring.OmegaInterpretation
open scoped FFL.FirstOrder.Arithmetic

variable {V W : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (embedding : MembershipEndEmbedding V W)
local notation "I" => arithmeticTranslation.Model V
local notation "A" => arithmeticTranslation.Model W

theorem numbers_zero : embedding.numbers (0 : I) = (0 : A) := by
  apply DirectTranslation.Model.ext
  rw [embedding.numbers_val,val_zero,val_zero]
  simpa only [zero_def] using embedding.map_empty

theorem numbers_one : embedding.numbers (1 : I) = (1 : A) := by
  apply DirectTranslation.Model.ext
  rw [embedding.numbers_val,val_one,val_one]
  simp only [one_def',embedding.map_singleton,embedding.map_empty]

theorem numbers_add (first second : I) : embedding.numbers (first+second) = embedding.numbers first+embedding.numbers second := by
  apply DirectTranslation.Model.ext
  rw [embedding.numbers_val,val_add,val_add,embedding.map_add _ _ (model_mem_omega second),
    embedding.numbers_val,embedding.numbers_val]

theorem numbers_mul (first second : I) : embedding.numbers (first*second) = embedding.numbers first*embedding.numbers second := by
  apply DirectTranslation.Model.ext
  rw [embedding.numbers_val,val_mul,val_mul,embedding.map_mul _ _ (model_mem_omega first) (model_mem_omega second),
    embedding.numbers_val,embedding.numbers_val]

theorem numbers_natCast (number : Nat) : embedding.numbers (number : I) = (number : A) := by
  induction number with
  | zero => simpa only [Nat.cast_zero] using embedding.numbers_zero
  | succ number induction =>
    rw [Nat.cast_succ,embedding.numbers_add,induction,embedding.numbers_one,Nat.cast_succ]

theorem numbers_affine (scale offset : Nat) (number : I) :
    embedding.numbers ((scale : I)*number+(offset : I)) = (scale : A)*embedding.numbers number+(offset : A) := by
  rw [embedding.numbers_add,embedding.numbers_mul,embedding.numbers_natCast,embedding.numbers_natCast]

theorem numbers_term {ξ : Type u} {n : Nat} (term : ArithmeticSemiterm ξ n)
    (bound : Fin n → I) (free : ξ → I) :
    embedding.numbers (term.val bound free) =
      term.val (fun i => embedding.numbers (bound i)) (fun x => embedding.numbers (free x)) := by
  induction term with
  | bvar i => rfl
  | fvar x => rfl
  | func symbol arguments induction =>
    cases symbol with
    | zero => exact embedding.numbers_zero
    | one => exact embedding.numbers_one
    | add =>
      change embedding.numbers ((arguments 0).val bound free+(arguments 1).val bound free) = _
      rw [embedding.numbers_add,induction 0,induction 1]
      rfl
    | mul =>
      change embedding.numbers ((arguments 0).val bound free*(arguments 1).val bound free) = _
      rw [embedding.numbers_mul,induction 0,induction 1]
      rfl

theorem numbers_term_val {ξ : Type u} {n : Nat} (term : ArithmeticSemiterm ξ n)
    (bound : Fin n → I) (free : ξ → I) :
    embedding.toEmbedding (term.val bound free).val =
      (term.val (fun i => embedding.numbers (bound i)) (fun x => embedding.numbers (free x))).val := by
  rw [←embedding.numbers_val,embedding.numbers_term]

theorem numbers_term_member_iff {n : Nat} (term : ArithmeticSemiterm Empty n)
    (bound : Fin n → I) (target : V) :
    (term.val bound Empty.elim).val ∈ target ↔
      (term.val (fun i => embedding.numbers (bound i)) Empty.elim).val ∈ embedding.toEmbedding target := by
  have transported := embedding.numbers_term_val term bound Empty.elim
  simp only [Empty.eq_elim] at transported
  rw [←transported,embedding.mem_iff]

end OpenTuring.SetTheory.MembershipEndEmbedding
