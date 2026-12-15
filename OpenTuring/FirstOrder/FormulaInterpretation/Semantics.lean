module
public import OpenTuring.FirstOrder.FormulaInterpretation

/-! Truth preservation for term and predicate templates along a surjective
map of carriers. Interpreted equality may therefore be a quotient relation;
function compatibility is required only for source function symbols. -/
@[expose] public section
namespace OpenTuring.FirstOrder.FormulaInterpretation
open FFL FFL.FirstOrder

variable {S T : Language} (interpretation : FormulaInterpretation S T)

structure Semantics {A : Type u} {B : Type v}
    (source : Tarski.Structure S B) (target : Tarski.Structure T A) where
  map : A → B
  surjective : ∀ b, ∃ a, map a = b
  function : ∀ {k} (f : S.Func k) (arguments : Fin k → A),
    map ((interpretation.terms.function f).val (s := target) arguments Empty.elim) =
      source.func f (map ∘ arguments)
  relation : ∀ {k} (r : S.Rel k) (arguments : Fin k → A),
    @Semiformula.Evalb T A k target arguments (interpretation.relation r) ↔
      source.rel r (map ∘ arguments)

namespace Semantics
variable {interpretation} {A : Type u} {B : Type v}
variable {source : Tarski.Structure S B} {target : Tarski.Structure T A}
variable (reading : interpretation.Semantics source target)

theorem term_value {ξ : Type w} {n : Nat} (bound : Fin n → A) (free : ξ → A)
    (term : Semiterm S ξ n) :
    reading.map ((interpretation.terms.translate term).val (s := target) bound free) =
      term.val (s := source) (reading.map ∘ bound) (reading.map ∘ free) := by
  induction term with
  | bvar i => rfl
  | fvar x => rfl
  | func f values ih =>
    rw [TermInterpretation.translate,TermInterpretation.val_embSubsts,reading.function]
    change source.func f (fun i => _) = source.func f (fun i => _)
    congr 1
    exact funext ih

theorem map_cons {n : Nat} (x : A) (env : Fin n → A) :
    reading.map ∘ (x :> env) = reading.map x :> (reading.map ∘ env) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem formula_value {ξ : Type w} {n : Nat} (p : Semiformula S ξ n)
    (bound : Fin n → A) (free : ξ → A) :
    (interpretation.translate p).Eval (s := target) bound free ↔
      p.Eval (s := source) (reading.map ∘ bound) (reading.map ∘ free) := by
  induction p using Semiformula.rec' with
  | hverum => rfl
  | hfalsum => rfl
  | hrel r values =>
    rw [translate_rel,Semiformula.eval_embSubsts]
    apply (reading.relation r _).trans
    apply Iff.of_eq
    apply congrArg (source.rel r)
    exact funext (fun i => reading.term_value bound free (values i))
  | hnrel r values =>
    rw [translate_nrel,LogicalConnective.HomClass.map_neg,Semiformula.eval_embSubsts]
    apply not_congr
    apply (reading.relation r _).trans
    apply Iff.of_eq
    apply congrArg (source.rel r)
    exact funext (fun i => reading.term_value bound free (values i))
  | hand p q hp hq => exact and_congr (hp bound) (hq bound)
  | hor p q hp hq => exact or_congr (hp bound) (hq bound)
  | hall p ih =>
    change (∀ x, (interpretation.translate p).Eval (s := target) (x :> bound) free) ↔
      ∀ y, p.Eval (s := source) (y :> (reading.map ∘ bound)) (reading.map ∘ free)
    constructor
    · intro truth y
      obtain ⟨x,rfl⟩ := reading.surjective y
      simpa only [reading.map_cons] using (ih (x :> bound)).mp (truth x)
    · intro truth x
      apply (ih (x :> bound)).mpr
      simpa only [reading.map_cons] using truth (reading.map x)
  | hexs p ih =>
    change (∃ x, (interpretation.translate p).Eval (s := target) (x :> bound) free) ↔
      ∃ y, p.Eval (s := source) (y :> (reading.map ∘ bound)) (reading.map ∘ free)
    constructor
    · rintro ⟨x,truth⟩
      exact ⟨reading.map x,by simpa only [reading.map_cons] using (ih (x :> bound)).mp truth⟩
    · rintro ⟨y,truth⟩
      obtain ⟨x,rfl⟩ := reading.surjective y
      exact ⟨x,(ih (x :> bound)).mpr (by simpa only [reading.map_cons] using truth)⟩

end Semantics
end OpenTuring.FirstOrder.FormulaInterpretation
