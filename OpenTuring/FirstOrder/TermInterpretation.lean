module
public import Foundation.FirstOrder.Tarski.Basic

/-! Interpret each function symbol by a scoped term in another language.
Arity need not be preserved by individual target symbols: a unary source
operation can, for example, be implemented by a binary symbol and a constant.
Translation respects substitution and ordinary term evaluation. -/
@[expose] public section
namespace OpenTuring.FirstOrder
open FFL FFL.FirstOrder

structure TermInterpretation (source target : Language) where
  function : {arity : Nat} → source.Func arity → ClosedSemiterm target arity

namespace TermInterpretation
variable {source target : Language} (interpretation : TermInterpretation source target)

def translate {ξ : Type u} {n : Nat} : Semiterm source ξ n → Semiterm target ξ n
  | .bvar i => .bvar i
  | .fvar x => .fvar x
  | .func symbol arguments =>
      Rew.embSubsts (fun i => translate (arguments i)) (interpretation.function symbol)

@[simp] theorem translate_bvar {ξ : Type u} {n : Nat} (i : Fin n) :
    interpretation.translate (.bvar i : Semiterm source ξ n) = .bvar i := rfl

@[simp] theorem translate_fvar {ξ : Type u} {n : Nat} (x : ξ) :
    interpretation.translate (.fvar x : Semiterm source ξ n) = .fvar x := rfl

theorem rew_embSubsts {L : Language} {ξ : Type u} {η : Type v} {k n m : Nat}
    (rew : Rew L ξ n η m) (arguments : Fin k → Semiterm L ξ n)
    (term : ClosedSemiterm L k) :
    rew (Rew.embSubsts arguments term) = Rew.embSubsts (fun i => rew (arguments i)) term := by
  have same : rew.comp (Rew.embSubsts arguments) = Rew.embSubsts (fun i => rew (arguments i)) := by
    apply Rew.ext
    · intro i
      simp only [Rew.comp_app,Rew.embSubsts_bvar]
    · intro impossible
      exact Empty.elim impossible
  exact Rew.ext' same term

theorem translate_bind {ξ : Type u} {η : Type v} {n m : Nat}
    (bound : Fin n → Semiterm source η m) (free : ξ → Semiterm source η m)
    (term : Semiterm source ξ n) :
    interpretation.translate (Rew.bind bound free term) =
      Rew.bind (fun i => interpretation.translate (bound i))
        (fun x => interpretation.translate (free x)) (interpretation.translate term) := by
  induction term with
  | bvar i => rfl
  | fvar x => rfl
  | func symbol arguments ih =>
    simp only [Rew.func',translate,rew_embSubsts]
    congr 1
    exact congrArg Rew.embSubsts (funext ih)

@[simp] theorem translate_subst {ξ : Type u} {n m : Nat}
    (values : Fin n → Semiterm source ξ m) (term : Semiterm source ξ n) :
    interpretation.translate (Rew.subst values term) =
      Rew.subst (fun i => interpretation.translate (values i)) (interpretation.translate term) := by
  simpa only [Rew.subst,translate_fvar] using
    interpretation.translate_bind values Semiterm.fvar term

@[simp] theorem translate_map {ξ : Type u} {η : Type v} {n m : Nat}
    (bound : Fin n → Fin m) (free : ξ → η) (term : Semiterm source ξ n) :
    interpretation.translate (Rew.map bound free term) =
      Rew.map bound free (interpretation.translate term) := by
  simpa only [Rew.map,translate_bvar,translate_fvar] using
    interpretation.translate_bind (fun i => .bvar (bound i)) (fun x => .fvar (free x)) term

@[simp] theorem translate_bShift {ξ : Type u} {n : Nat} (term : Semiterm source ξ n) :
    interpretation.translate (Rew.bShift term) = Rew.bShift (interpretation.translate term) :=
  interpretation.translate_map Fin.succ id term

@[simp] theorem translate_embSubsts {ξ : Type u} {n m : Nat}
    (values : Fin n → Semiterm source ξ m) (term : ClosedSemiterm source n) :
    interpretation.translate (Rew.embSubsts values term) =
      Rew.embSubsts (fun i => interpretation.translate (values i)) (interpretation.translate term) := by
  rw [Rew.embSubsts,translate_bind]
  congr 1
  apply Rew.ext
  · intro i
    rfl
  · intro impossible
    exact Empty.elim impossible

theorem val_embSubsts {L : Language} {V : Type u} (ambient : Tarski.Structure L V)
    {ξ : Type v} {k n : Nat} (bound : Fin n → V) (free : ξ → V)
    (arguments : Fin k → Semiterm L ξ n) (term : ClosedSemiterm L k) :
    (Rew.embSubsts arguments term).val (s := ambient) bound free =
      term.val (s := ambient) (fun i => (arguments i).val (s := ambient) bound free) Empty.elim := by
  rw [Semiterm.val_rew]
  congr 1
  exact funext (fun impossible => Empty.elim impossible)

/-- Compatibility is local to the finite term replacing each symbol. It
contains no formula-validity or derivability assumption. -/
def Compatible {V : Type u} (sourceStructure : Tarski.Structure source V)
    (targetStructure : Tarski.Structure target V) : Prop :=
  ∀ {arity} (symbol : source.Func arity) (values : Fin arity → V),
    (interpretation.function symbol).val (s := targetStructure) values Empty.elim =
      sourceStructure.func symbol values

theorem eval_translate {V : Type u} {ξ : Type v} {n : Nat}
    (sourceStructure : Tarski.Structure source V) (targetStructure : Tarski.Structure target V)
    (compatible : interpretation.Compatible sourceStructure targetStructure)
    (bound : Fin n → V) (free : ξ → V) (term : Semiterm source ξ n) :
    (interpretation.translate term).val (s := targetStructure) bound free =
      term.val (s := sourceStructure) bound free := by
  induction term with
  | bvar i => rfl
  | fvar x => rfl
  | func symbol arguments ih =>
    rw [translate,val_embSubsts,compatible]
    change sourceStructure.func symbol (fun i => _) = sourceStructure.func symbol (fun i => _)
    congr 1
    exact funext ih

end TermInterpretation
end OpenTuring.FirstOrder
