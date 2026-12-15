module
public import OpenTuring.Logic.Membership.SortedFormula
public import OpenTuring.Logic.Membership.Foundation.Scoped

/-! Fixed Foundation formulas for bounded sorted membership semantics.
The templates are syntax supplied independently of the model. All ambient
parameters remain explicit, including beneath the bounded quantifiers. -/
@[expose] public section

namespace OpenTuring.Logic.Membership.Foundation

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

structure SortedTemplates (Srt : Type u) (parameters : Nat) where
  domain : Srt → SetTheorySemisentence (parameters + 1)
  membership : Srt → SetTheorySemisentence (parameters + 2)

namespace SortedTemplates

variable {Srt : Type u} {Adjacent : Srt → Srt → Prop} {k : Nat}

def translate {ξ : Type v} (templates : SortedTemplates Srt k) :
    {n m : Nat} → {types : Fin n → Srt} → (Fin k → SetTheorySemiterm ξ m) →
      SortedFormula Adjacent types → (Fin n → SetTheorySemiterm ξ m) → SetTheorySemiformula ξ m
  | _, _, _, _, .falsity, _ => ⊥
  | _, _, _, _, .equal i j _, env => op(=).operator ![env i, env j]
  | _, _, types, parameters, .member i j _, env =>
      (Rew.embSubsts (env i :> env j :> parameters)) ▹ templates.membership (types i)
  | _, _, _, parameters, .both p q, env =>
      templates.translate parameters p env ⋏ templates.translate parameters q env
  | _, _, _, parameters, .either p q, env =>
      templates.translate parameters p env ⋎ templates.translate parameters q env
  | _, _, _, parameters, .implies p q, env =>
      templates.translate parameters p env 🡒 templates.translate parameters q env
  | _, _, _, parameters, .all sort p, env =>
      ∀¹ ((Rew.embSubsts (#0 :> Rew.bShift ∘ parameters)) ▹ templates.domain sort 🡒
        templates.translate (Rew.bShift ∘ parameters) p (#0 :> Rew.bShift ∘ env))
  | _, _, _, parameters, .ex sort p, env =>
      ∃¹ ((Rew.embSubsts (#0 :> Rew.bShift ∘ parameters)) ▹ templates.domain sort ⋏
        templates.translate (Rew.bShift ∘ parameters) p (#0 :> Rew.bShift ∘ env))

variable {V : Type} [SetStructure V]

theorem shifted_values {ξ : Type} {n m : Nat} (terms : Fin n → SetTheorySemiterm ξ m)
    (bound : Fin m → V) (free : ξ → V) (x : V) :
    Semiterm.val (x :> bound) free ∘ (Rew.bShift ∘ terms) = Semiterm.val bound free ∘ terms := by
  funext i
  simp

theorem inserted_values {ξ : Type} {n m : Nat} (terms : Fin n → SetTheorySemiterm ξ m)
    (bound : Fin m → V) (free : ξ → V) (x : V) :
    Semiterm.val (x :> bound) free ∘ (#0 :> Rew.bShift ∘ terms) =
      x :> Semiterm.val bound free ∘ terms := by
  funext i
  cases i using Fin.cases <;> simp

theorem cons_eq_cases {α : Type v} {n : Nat} (x : α) (v : Fin n → α) :
    (x :> v) = Fin.cases x v := by
  funext i
  cases i using Fin.cases <;> rfl

theorem translate_eval {ξ : Type} (templates : SortedTemplates Srt k)
    {n m : Nat} {types : Fin n → Srt} (parameters : Fin k → SetTheorySemiterm ξ m)
    (formula : SortedFormula Adjacent types) (env : Fin n → SetTheorySemiterm ξ m)
    (bound : Fin m → V) (free : ξ → V) :
    (templates.translate parameters formula env).Eval bound free ↔
      formula.Holds
        (fun sort x => (templates.domain sort).Evalb (x :> Semiterm.val bound free ∘ parameters))
        (fun sort x y => (templates.membership sort).Evalb (x :> y :> Semiterm.val bound free ∘ parameters))
        (Semiterm.val bound free ∘ env) := by
  induction formula generalizing m with
  | falsity => rfl
  | equal i j same => simp [translate, SortedFormula.Holds]
  | member i j next => simp [translate, SortedFormula.Holds, Matrix.comp_vecCons'']
  | both p q hp hq =>
    exact and_congr (hp parameters env bound) (hq parameters env bound)
  | either p q hp hq =>
    exact or_congr (hp parameters env bound) (hq parameters env bound)
  | implies p q hp hq =>
    simpa only [translate, LogicalConnective.HomClass.map_imply,
      LogicalConnective.Prop.arrow_eq, SortedFormula.Holds] using
        imp_congr (hp parameters env bound) (hq parameters env bound)
  | all sort p ih =>
    simp only [translate, Semiformula.eval_all, LogicalConnective.HomClass.map_imply,
      LogicalConnective.Prop.arrow_eq, SortedFormula.Holds]
    apply forall_congr'
    intro x
    apply imp_congr
    · simp only [Semiformula.eval_embSubsts, inserted_values]
    · have child := ih (Rew.bShift ∘ parameters) (#0 :> Rew.bShift ∘ env) (x :> bound)
      simp only [shifted_values, inserted_values] at child
      rw [cons_eq_cases x (Semiterm.val bound free ∘ env)] at child
      exact child
  | ex sort p ih =>
    simp only [translate, Semiformula.eval_ex, LogicalConnective.HomClass.map_and,
      LogicalConnective.Prop.and_eq, SortedFormula.Holds]
    apply exists_congr
    intro x
    apply and_congr
    · simp only [Semiformula.eval_embSubsts, inserted_values]
    · have child := ih (Rew.bShift ∘ parameters) (#0 :> Rew.bShift ∘ env) (x :> bound)
      simp only [shifted_values, inserted_values] at child
      rw [cons_eq_cases x (Semiterm.val bound free ∘ env)] at child
      exact child

end SortedTemplates
end OpenTuring.Logic.Membership.Foundation
