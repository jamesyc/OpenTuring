module
public import OpenTuring.Calculus.Applicative.FirstOrder.CoreModels
public import OpenTuring.Calculus.Applicative.FirstOrder.QuotientReadback

/-! The optional three readback sentences and their meaning on the actual
congruence quotient. The raw header and diagonal-witness operations need
not respect the congruence; their equations give represented headers and
an existential diagonal witness after passing to the quotient. -/
@[expose] public section
namespace OpenTuring.Calculus.Applicative.FirstOrder
open FFL FFL.FirstOrder
variable {A : Type u}

def readbackCondition (s : Operations A) (R : A → A → Prop)
    (clause : ReadbackClause) (v : Fin 4 → A) : Prop :=
  match clause with
  | .header => R (s.app (s.header (v 0)) (v 1)) (Splitting.T s.toSignature (v 1) (v 0))
  | .retrieval => R (s.app s.base (s.header (v 0))) (s.constant (v 0))
  | .diagonal => R (s.app (Splitting.T s.toSignature
      (s.sample (v 0) (s.argument (v 0) (v 0)))
      (s.initial (v 0) (s.argument (v 0) (v 0)))) (s.app (v 0) (v 1)))
      (s.app (s.argument (v 0) (v 0)) (s.header (v 1)))

theorem readbackBody_value (s : Operations A) (R : A → A → Prop)
    (clause : ReadbackClause) (v : Fin 4 → A) :
    letI := structureOf s R
    A ⊧/v (Syntax.readbackBody clause) ↔ readbackCondition s R clause v := by
  let := structureOf s R
  cases clause <;>
    simp [Syntax.readbackBody,Syntax.related,Syntax.app,Syntax.header,Syntax.constant,
      Syntax.base,Syntax.argument,Syntax.test,Syntax.tester,Syntax.sample,Syntax.read,
      Syntax.project,Syntax.initial,Syntax.x,Syntax.y,readbackCondition,
      Operations.sample,Operations.read,Operations.project,Operations.initial,Splitting.T] <;> rfl

theorem readbackConditions_iff (s : Operations A) (R : A → A → Prop) :
    (∀ clause v, readbackCondition s R clause v) ↔ ReadbackLaws s R := by
  constructor
  · intro h
    exact ⟨fun x y => h .header ![x,y,x,x],fun x => h .retrieval ![x,x,x,x],
      fun f x => h .diagonal ![f,x,f,f]⟩
  · intro h clause v
    cases clause with
    | header => exact h.header _ _
    | retrieval => exact h.retrieval _
    | diagonal => exact h.diagonal _ _

theorem coreTheory_subset : coreTheory ⊆ readbackTheory := by
  intro p member
  obtain ⟨clause,_,rfl⟩ := List.mem_map.mp member
  exact List.mem_map.mpr ⟨.inl clause,clauses_complete _,rfl⟩

theorem readbackTheory_models_iff [Nonempty A] (s : Operations A) (R : A → A → Prop) :
    letI := structureOf s R
    A↓[language] ⊧* readbackTheory ↔ CoreHolds s R ∧ ReadbackLaws s R := by
  let := structureOf s R
  constructor
  · intro model
    have coreModel : A↓[language] ⊧* coreTheory :=
      ⟨fun _ member => model.models _ (coreTheory_subset member)⟩
    refine ⟨(coreTheory_models_iff s R).mp coreModel,(readbackConditions_iff s R).mp ?_⟩
    intro clause values
    have member : Syntax.sentence (.inr clause) ∈ readbackTheory :=
      List.mem_map.mpr ⟨.inr clause,clauses_complete _,rfl⟩
    have sentenceHolds := model.models _ member
    have all : ∀ v : Fin 4 → A, A ⊧/v (Syntax.readbackBody clause) := by
      simpa [models_iff,Syntax.sentence,Syntax.body] using sentenceHolds
    exact (readbackBody_value s R clause values).mp (all values)
  · rintro ⟨core,extra⟩
    have coreValid := (coreConditions_iff s R).mpr core
    have extraValid := (readbackConditions_iff s R).mpr extra
    refine ⟨?_⟩
    intro p member
    obtain ⟨clause,_,rfl⟩ := List.mem_map.mp member
    simp only [models_iff,Syntax.sentence,Semiformula.eval_allClosure]
    intro values
    cases clause with
    | inl clause => exact (coreBody_value s R clause values).mpr (coreValid clause values)
    | inr clause => exact (readbackBody_value s R clause values).mpr (extraValid clause values)

end OpenTuring.Calculus.Applicative.FirstOrder
