module
public import OpenTuring.Calculus.Applicative.FirstOrder.Syntax
public import Mathlib.Tactic.FinCases

/-! The literal core sentences have exactly the advertised algebraic
meaning, including the distinction between a native congruence predicate
and logical equality on raw representatives. -/
@[expose] public section
namespace OpenTuring.Calculus.Applicative.FirstOrder
open FFL FFL.FirstOrder

variable {A : Type u}

def operationsOf [Tarski.Structure language A] : Operations A where
  tester := Tarski.Structure.func (L := language) FunctionSymbol.tester ![]
  substitution := Tarski.Structure.func (L := language) FunctionSymbol.substitution ![]
  base := Tarski.Structure.func (L := language) FunctionSymbol.base ![]
  constant x := Tarski.Structure.func (L := language) FunctionSymbol.constant ![x]
  header x := Tarski.Structure.func (L := language) FunctionSymbol.header ![x]
  app x y := Tarski.Structure.func (L := language) FunctionSymbol.application ![x,y]
  argument x y := Tarski.Structure.func (L := language) FunctionSymbol.argument ![x,y]

def relationOf [Tarski.Structure language A] (x y : A) : Prop :=
  Tarski.Structure.rel (L := language) RelationSymbol.related ![x,y]

theorem reconstruct (ambient : Tarski.Structure language A) :
    structureOf (@operationsOf A ambient) (@relationOf A ambient) = ambient := by
  have v0 (values : Fin 0 → A) : ![] = values := funext (fun i => Fin.elim0 i)
  have v1 (values : Fin 1 → A) : ![values 0] = values := by
    funext i
    rw [Fin.eq_zero i]
    rfl
  have v2 (values : Fin 2 → A) : ![values 0,values 1] = values := by
    funext i
    fin_cases i <;> rfl
  apply Tarski.Structure.ext
  · funext arity symbol values
    cases symbol with
    | tester => change ambient.func _ ![] = ambient.func _ values; rw [v0]
    | substitution => change ambient.func _ ![] = ambient.func _ values; rw [v0]
    | base => change ambient.func _ ![] = ambient.func _ values; rw [v0]
    | constant => change ambient.func _ ![values 0] = ambient.func _ values; rw [v1]
    | header => change ambient.func _ ![values 0] = ambient.func _ values; rw [v1]
    | application => change ambient.func _ ![values 0,values 1] = ambient.func _ values; rw [v2]
    | argument => change ambient.func _ ![values 0,values 1] = ambient.func _ values; rw [v2]
  · funext arity symbol values
    cases symbol
    change ambient.rel _ ![values 0,values 1] = ambient.rel _ values
    rw [v2]

def CoreHolds (s : Operations A) (R : A → A → Prop) : Prop :=
  Splitting.Congruence s.toSignature R ∧ Splitting.PositiveLaws s.toSignature R ∧
    ¬R (Splitting.eye s.toSignature) (Splitting.K s.toSignature (Splitting.eye s.toSignature)) ∧
      ∀ x y, Splitting.Split s.toSignature R x y

def coreCondition (s : Operations A) (R : A → A → Prop) (clause : CoreClause) (v : Fin 4 → A) : Prop :=
  match clause with
  | .reflexive => R (v 0) (v 0)
  | .symmetric => R (v 0) (v 1) → R (v 1) (v 0)
  | .transitive => R (v 0) (v 1) ∧ R (v 1) (v 2) → R (v 0) (v 2)
  | .application => R (v 0) (v 1) ∧ R (v 2) (v 3) → R (s.app (v 0) (v 2)) (s.app (v 1) (v 3))
  | .constant => R (s.app (s.constant (v 0)) (v 1)) (v 0)
  | .substitution => R (s.app (s.app (s.app s.substitution (v 1)) (v 2)) (v 0))
      (s.app (s.app (v 1) (s.constant (v 0))) (s.app (v 2) (v 0)))
  | .diagonal => R (s.app (Splitting.T s.toSignature (v 0) (v 0)) (v 1)) (v 1)
  | .lens => R (s.app (Splitting.look s.toSignature (v 0) (v 1)) (s.app (v 2) (v 0)))
      (s.app (Splitting.T s.toSignature (v 0) (v 1)) (s.app (v 2) (v 1)))
  | .separated => ¬R (Splitting.eye s.toSignature) (Splitting.K s.toSignature (Splitting.eye s.toSignature))
  | .split => R (v 0) (v 1) ∨
      R (s.app (Splitting.T s.toSignature (v 0) (v 1)) (v 2))
        (s.app (Splitting.T s.toSignature (v 0) (v 1)) (v 3))

theorem coreBody_value (s : Operations A) (R : A → A → Prop) (clause : CoreClause) (v : Fin 4 → A) :
    letI := structureOf s R
    A ⊧/v (Syntax.coreBody clause) ↔ coreCondition s R clause v := by
  letI := structureOf s R
  cases clause <;> simp [Syntax.coreBody,Syntax.related,Syntax.app,Syntax.constant,Syntax.substitution,
    Syntax.test,Syntax.tester,Syntax.eye,Syntax.look,Syntax.argument,Syntax.x,Syntax.y,Syntax.z,Syntax.w,
    structureOf,coreCondition,Splitting.T,Splitting.K,Splitting.S,Splitting.eye,Splitting.look] <;> rfl

theorem coreConditions_iff (s : Operations A) (R : A → A → Prop) :
    (∀ clause v, coreCondition s R clause v) ↔ CoreHolds s R := by
  constructor
  · intro h
    refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_,?_⟩
    · intro x
      exact h .reflexive ![x,x,x,x]
    · intro x y r
      exact h .symmetric ![x,y,x,x] r
    · intro x y z r t
      exact h .transitive ![x,y,z,x] ⟨r,t⟩
    · intro f g x y r t
      exact h .application ![f,g,x,y] ⟨r,t⟩
    · intro x y
      exact h .constant ![x,y,x,x]
    · intro x u v
      exact h .substitution ![x,u,v,x]
    · intro x u
      exact h .diagonal ![x,u,x,x]
    · intro x y u
      exact h .lens ![x,y,u,x]
    · exact h .separated ![s.tester,s.tester,s.tester,s.tester]
    · intro x y
      by_cases same : R x y
      · exact Or.inl same
      · exact Or.inr (fun u v => (h .split ![x,y,u,v]).resolve_left same)
  · rintro ⟨c,e,separate,split⟩ clause v
    cases clause with
    | reflexive => exact c.refl _
    | symmetric => exact fun h => c.sym h
    | transitive => exact fun h => c.tr h.1 h.2
    | application => exact fun h => c.ap h.1 h.2
    | constant => exact e.k _ _
    | substitution => exact e.b _ _ _
    | diagonal => exact e.diag _ _
    | lens => exact e.lens _ _ _
    | separated => exact separate
    | split =>
      rcases split (v 0) (v 1) with same | constant
      · exact Or.inl same
      · exact Or.inr (constant (v 2) (v 3))

theorem coreTheory_models_iff [Nonempty A] (s : Operations A) (R : A → A → Prop) :
    letI := structureOf s R
    A↓[language] ⊧* coreTheory ↔ CoreHolds s R := by
  letI := structureOf s R
  rw [←coreConditions_iff s R]
  constructor
  · intro model clause values
    have member : Syntax.sentence (.inl clause) ∈ coreTheory :=
      List.mem_map.mpr ⟨clause,coreClauses_complete clause,rfl⟩
    have sentenceHolds := model.models _ member
    have all : ∀ v : Fin 4 → A, A ⊧/v (Syntax.coreBody clause) := by
      simpa [models_iff,Syntax.sentence,Syntax.body] using sentenceHolds
    exact (coreBody_value s R clause values).mp (all values)
  · intro valid
    refine ⟨?_⟩
    intro p member
    obtain ⟨clause,_,rfl⟩ := List.mem_map.mp member
    simp only [models_iff,Syntax.sentence,Semiformula.eval_allClosure]
    intro values
    exact (coreBody_value s R clause values).mpr (valid clause values)

end OpenTuring.Calculus.Applicative.FirstOrder
