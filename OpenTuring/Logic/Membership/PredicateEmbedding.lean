module
public import OpenTuring.Logic.Membership.ScopedFormula
public import Foundation.FirstOrder.Tarski.Basic

/-! Embed the shared scoped membership syntax into any first-order language
with two displayed binary predicates. Its equality predicate need not be
logical equality: a surjective quotient reading supplies exactly the semantic
conditions required by the translation. -/
@[expose] public section
namespace OpenTuring.Logic.Membership.PredicateEmbedding
open FFL FFL.FirstOrder

def embed {L : Language} (equal member : L.Rel 2) :
    (p : OpenTuring.Logic.Membership.Formula) → {n : Nat} → Bound p n → Semisentence L n
  | .bot,_,_ => .falsum
  | .mem i j,_,scope => .rel member ![.bvar ⟨i,scope.1⟩,.bvar ⟨j,scope.2⟩]
  | .eq i j,_,scope => .rel equal ![.bvar ⟨i,scope.1⟩,.bvar ⟨j,scope.2⟩]
  | .and p q,_,scope => .and (embed equal member p scope.1) (embed equal member q scope.2)
  | .or p q,_,scope => .or (embed equal member p scope.1) (embed equal member q scope.2)
  | .imp p q,_,scope => embed equal member p scope.1 🡒 embed equal member q scope.2
  | .all p,_,scope => .all (embed equal member p scope)
  | .ex p,_,scope => .exs (embed equal member p scope)

def sentence {L : Language} (equal member : L.Rel 2)
    (p : OpenTuring.Logic.Membership.Sentence) : FFL.FirstOrder.Sentence L :=
  embed equal member p.formula p.bound

structure QuotientReading {L : Language} {A : Type u} {B : Type v}
    (ambient : Tarski.Structure L A) (equal member : L.Rel 2) (E : B → B → Prop) where
  map : A → B
  surjective : ∀ b, ∃ a, map a = b
  equal_spec : ∀ a b, ambient.rel equal ![a,b] ↔ map a = map b
  member_spec : ∀ a b, ambient.rel member ![a,b] ↔ E (map a) (map b)

namespace QuotientReading
variable {L : Language} {A : Type u} {B : Type v} {ambient : Tarski.Structure L A}
variable {equal member : L.Rel 2} {E : B → B → Prop}
variable (reading : QuotientReading ambient equal member E)

private theorem eval_atom {n : Nat} (relation : L.Rel 2) (env : Fin n → A) (i j : Fin n) :
    @Semiformula.Evalb L A n ambient env (.rel relation ![.bvar i,.bvar j]) ↔
      ambient.rel relation ![env i,env j] := by
  let := ambient
  change ambient.rel relation
    (fun k => Semiterm.val env Empty.elim ((![.bvar i,.bvar j] : Fin 2 → Semiterm L Empty n) k)) ↔ _
  have same :
      (fun k => Semiterm.val env Empty.elim ((![.bvar i,.bvar j] : Fin 2 → Semiterm L Empty n) k)) =
        ![env i,env j] := by
    funext k
    cases k using Fin.cases with
    | zero => rfl
    | succ k =>
      cases k using Fin.cases with
      | zero => rfl
      | succ k => exact Fin.elim0 k
  exact Iff.of_eq (congrArg (ambient.rel relation) same)

theorem eval_embed (p : OpenTuring.Logic.Membership.Formula) {n : Nat}
    (scope : Bound p n) (env : Fin n → A) :
    @Semiformula.Evalb L A n ambient env (embed equal member p scope) ↔
      p.evalScoped E scope (fun i => reading.map (env i)) := by
  induction p generalizing n with
  | bot => rfl
  | mem i j => exact (eval_atom member env ⟨i,scope.1⟩ ⟨j,scope.2⟩).trans (reading.member_spec _ _)
  | eq i j => exact (eval_atom equal env ⟨i,scope.1⟩ ⟨j,scope.2⟩).trans (reading.equal_spec _ _)
  | and p q hp hq => exact and_congr (hp scope.1 env) (hq scope.2 env)
  | or p q hp hq => exact or_congr (hp scope.1 env) (hq scope.2 env)
  | imp p q hp hq =>
    simp only [embed,LogicalConnective.HomClass.map_imply,LogicalConnective.Prop.arrow_eq,Formula.evalScoped]
    exact imp_congr (hp scope.1 env) (hq scope.2 env)
  | all p ih =>
    change (∀ x : A, @Semiformula.Evalb L A (n+1) ambient (Fin.cases x env) (embed equal member p scope)) ↔
      ∀ y : B, p.evalScoped E scope (Fin.cases y (fun i => reading.map (env i)))
    have mapped (x : A) :
        (fun i => reading.map (Fin.cases x env i)) = Fin.cases (reading.map x) (fun i => reading.map (env i)) := by
      funext i
      cases i using Fin.cases <;> rfl
    constructor
    · intro truth y
      obtain ⟨x,rfl⟩ := reading.surjective y
      have result := (ih scope (Fin.cases x env)).mp (truth x)
      simpa only [mapped] using result
    · intro truth x
      apply (ih scope (Fin.cases x env)).mpr
      simpa only [mapped] using truth (reading.map x)
  | ex p ih =>
    change (∃ x : A, @Semiformula.Evalb L A (n+1) ambient (Fin.cases x env) (embed equal member p scope)) ↔
      ∃ y : B, p.evalScoped E scope (Fin.cases y (fun i => reading.map (env i)))
    have mapped (x : A) :
        (fun i => reading.map (Fin.cases x env i)) = Fin.cases (reading.map x) (fun i => reading.map (env i)) := by
      funext i
      cases i using Fin.cases <;> rfl
    constructor
    · rintro ⟨x,truth⟩
      refine ⟨reading.map x,?_⟩
      simpa only [mapped] using (ih scope (Fin.cases x env)).mp truth
    · rintro ⟨y,truth⟩
      obtain ⟨x,rfl⟩ := reading.surjective y
      refine ⟨x,(ih scope (Fin.cases x env)).mpr ?_⟩
      simpa only [mapped] using truth

end QuotientReading
end OpenTuring.Logic.Membership.PredicateEmbedding
