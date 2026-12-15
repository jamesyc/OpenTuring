module
public import OpenTuring.FirstOrder.TermInterpretation

/-! A first-order syntax interpretation with explicit term and predicate
templates. Each template has exactly the argument slots of its source
symbol. Logical equality receives no special treatment. The substitution
laws support structural transport and instantiation of proof templates. -/
@[expose] public section
namespace OpenTuring.FirstOrder
open FFL FFL.FirstOrder

structure FormulaInterpretation (source target : Language) where
  terms : TermInterpretation source target
  relation : {arity : Nat} → source.Rel arity → Semisentence target arity

namespace FormulaInterpretation
variable {source target : Language} (interpretation : FormulaInterpretation source target)

def translateAux {ξ : Type u} {n : Nat} : Semiformula source ξ n → Semiformula target ξ n
  | ⊤ => ⊤
  | ⊥ => ⊥
  | .rel symbol values =>
      Rew.embSubsts (fun i => interpretation.terms.translate (values i)) ▹ interpretation.relation symbol
  | .nrel symbol values =>
      ∼(Rew.embSubsts (fun i => interpretation.terms.translate (values i)) ▹ interpretation.relation symbol)
  | p ⋏ q => translateAux p ⋏ translateAux q
  | p ⋎ q => translateAux p ⋎ translateAux q
  | ∀¹ p => ∀¹ translateAux p
  | ∃¹ p => ∃¹ translateAux p

theorem translateAux_neg {ξ : Type u} {n : Nat} (p : Semiformula source ξ n) :
    interpretation.translateAux (∼p) = ∼interpretation.translateAux p := by
  induction p using Semiformula.rec' <;> simp [translateAux, *]

def translate {ξ : Type u} {n : Nat} : Semiformula source ξ n →ˡᶜ Semiformula target ξ n where
  toTr := interpretation.translateAux
  map_top' := rfl
  map_bot' := rfl
  map_and' := fun _ _ => rfl
  map_or' := fun _ _ => rfl
  map_neg' := interpretation.translateAux_neg
  map_imply' := by
    simp [Semiformula.imp_eq,translateAux_neg,←Semiformula.neg_eq,translateAux]

@[simp] theorem translate_rel {ξ : Type u} {n k : Nat} (symbol : source.Rel k)
    (values : Fin k → Semiterm source ξ n) :
    interpretation.translate (.rel symbol values) =
      Rew.embSubsts (fun i => interpretation.terms.translate (values i)) ▹ interpretation.relation symbol := rfl

@[simp] theorem translate_nrel {ξ : Type u} {n k : Nat} (symbol : source.Rel k)
    (values : Fin k → Semiterm source ξ n) :
    interpretation.translate (.nrel symbol values) =
      ∼(Rew.embSubsts (fun i => interpretation.terms.translate (values i)) ▹ interpretation.relation symbol) := rfl

@[simp] theorem translate_all {ξ : Type u} {n : Nat} (p : Semiformula source ξ (n+1)) :
    interpretation.translate (∀¹ p) = ∀¹ interpretation.translate p := rfl

@[simp] theorem translate_exs {ξ : Type u} {n : Nat} (p : Semiformula source ξ (n+1)) :
    interpretation.translate (∃¹ p) = ∃¹ interpretation.translate p := rfl

theorem rew_embSubsts {L : Language} {ξ : Type u} {η : Type v} {k n m : Nat}
    (rew : Rew L ξ n η m) (arguments : Fin k → Semiterm L ξ n)
    (p : Semisentence L k) :
    rew ▹ (Rew.embSubsts arguments ▹ p) =
      Rew.embSubsts (fun i => rew (arguments i)) ▹ p := by
  rw [← TransitiveRewriting.comp_app]
  have same : rew.comp (Rew.embSubsts arguments) = Rew.embSubsts (fun i => rew (arguments i)) := by
    apply Rew.ext
    · intro i
      simp only [Rew.comp_app,Rew.embSubsts_bvar]
    · intro impossible
      exact Empty.elim impossible
  rw [same]

theorem translate_bind {ξ : Type u} {η : Type v} {n m : Nat}
    (bound : Fin n → Semiterm source η m) (free : ξ → Semiterm source η m)
    (p : Semiformula source ξ n) :
    interpretation.translate (Rew.bind bound free ▹ p) =
      Rew.bind (fun i => interpretation.terms.translate (bound i))
        (fun x => interpretation.terms.translate (free x)) ▹ interpretation.translate p := by
  induction p using Semiformula.rec' generalizing η m <;>
    simp [translate_rel,translate_nrel,interpretation.terms.translate_bind,Rew.q_bind,
      rew_embSubsts,Matrix.comp_vecCons',interpretation.terms.translate_bShift,Function.comp_def, *]

theorem translate_map {ξ : Type u} {η : Type v} {n m : Nat}
    (bound : Fin n → Fin m) (free : ξ → η) (p : Semiformula source ξ n) :
    interpretation.translate (Rew.map bound free ▹ p) =
      Rew.map bound free ▹ interpretation.translate p := by
  simpa only [Rew.map,TermInterpretation.translate_bvar,TermInterpretation.translate_fvar] using
    interpretation.translate_bind (fun i => .bvar (bound i)) (fun x => .fvar (free x)) p

theorem translate_subst {ξ : Type u} {n m : Nat} (values : Fin n → Semiterm source ξ m)
    (p : Semiformula source ξ n) :
    interpretation.translate (p ⇜ values) =
      (interpretation.translate p) ⇜ (fun i => interpretation.terms.translate (values i)) := by
  simpa only [Rewriting.subst,Rew.subst,TermInterpretation.translate_fvar] using
    interpretation.translate_bind values Semiterm.fvar p

theorem translate_subst_one {ξ : Type u} (term : Semiterm source ξ 0)
    (p : Semiformula source ξ 1) :
    interpretation.translate (p/[term]) =
      (interpretation.translate p)/[interpretation.terms.translate term] := by
  rw [translate_subst]
  have same : (fun i : Fin 1 => interpretation.terms.translate ((![term] : Fin 1 → Semiterm source ξ 0) i)) =
      ![interpretation.terms.translate term] := by
    funext i
    exact Fin.cases rfl (fun impossible => Fin.elim0 impossible) i
  rw [same]

theorem translate_shift {n : Nat} (p : Semiproposition source n) :
    interpretation.translate (Rewriting.shift p) = Rewriting.shift (interpretation.translate p) :=
  interpretation.translate_map id Nat.succ p

theorem translate_free {n : Nat} (p : Semiproposition source (n+1)) :
    interpretation.translate (Rewriting.free p) = Rewriting.free (interpretation.translate p) := by
  simp [Rewriting.free,Rew.free,translate_bind,Function.comp_def,Matrix.comp_vecConsLast]

theorem translate_emb {ξ : Type u} {n : Nat} (p : Semisentence source n) :
    interpretation.translate (Rewriting.emb p : Semiformula source ξ n) =
      Rewriting.emb (interpretation.translate p) := by
  simp only [Rewriting.emb,Rew.emb,Rew.map,translate_bind,TermInterpretation.translate_bvar]
  congr 1

end FormulaInterpretation
end OpenTuring.FirstOrder
