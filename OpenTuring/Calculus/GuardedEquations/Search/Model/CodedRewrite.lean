module
public import OpenTuring.Calculus.GuardedEquations.Search.Model.CodedTemplate

open OpenTuring.Arithmetic.CodedVector (appendVector appendVector_assoc)
open OpenTuring.Arithmetic.InternalTrace (Chain)
@[expose] public section

namespace OpenTuring.Equational.SearchProgram

open OpenTuring.Calculus.RelationEquations
open OpenTuring.Calculus.RelationEquations.Guarded.Templates (Pattern Equation equations)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def ModelSubstitution (v : M) : Prop :=
  len v = 4 ∧ ClosedVector 0 v.[0] ∧ ClosedVector 0 v.[1] ∧
    ClosedVector 0 v.[2] ∧ ClosedVector 3 v.[3]

theorem modelSubstitution_definable : 𝚺ᴬ₁-Predicate (ModelSubstitution (M := M)) := by
  have closed := closedVector_definable (M := M)
  unfold ModelSubstitution
  definability

def modelMatch (p : Pattern) (values front rest word : M) : Prop :=
  word = contextWord front (modelTemplate values p) rest

theorem modelMatch_definable (p : Pattern) : 𝚺ᴬ₁-Relation₄ (modelMatch (M := M) p) := by
  let : 𝚺ᴬ₁-Function₁ (fun v : M => modelTemplate v p) := modelTemplate_definable p
  let : 𝚺ᴬ₁-Function₃ (contextWord (M := M)) := contextWord_definable
  have value : 𝚺ᴬ₁.DefinableFunction (fun v : Fin 3 → M => modelTemplate (v 0) p) :=
    Bounding.HierarchySymbol.DefinableFunction₁.comp (F := fun u => modelTemplate u p) (.var 0)
  have word : 𝚺ᴬ₁-Function₃ (fun (v l r : M) => contextWord l (modelTemplate v p) r) :=
    Bounding.HierarchySymbol.DefinableFunction₃.comp (F := contextWord) (.var 1) value (.var 2)
  have graph : 𝚺ᴬ₁.Definable (fun v : Fin 4 → M =>
      v 0 = contextWord (v 2) (modelTemplate (v 1) p) (v 3)) := word
  exact graph.retraction (![3,0,1,2] : Fin 4 → Fin 4)

/-! Contextual rewriting of coded words in IΣ₁. A guard accepts one entire
substitution, so its four slots need not be independent. Definability of the
guard is needed only to prove definability of the generated relations. -/
namespace CodedRewrite

variable (allowed : M → Prop)

def Row (e : Equation) (old new : M) : Prop :=
  ∃ values front rest : M, allowed values ∧
    ((modelMatch e.1 values front rest old ∧ modelMatch e.2 values front rest new) ∨
      (modelMatch e.2 values front rest old ∧ modelMatch e.1 values front rest new))

theorem row_definable (values : 𝚺ᴬ₁-Predicate allowed) (e : Equation) :
    𝚺ᴬ₁-Relation (Row allowed e) := by
  have lhs := modelMatch_definable (M := M) e.1
  have rhs := modelMatch_definable (M := M) e.2
  have body : 𝚺ᴬ₁.Definable (fun v : Fin 5 → M =>
      allowed (v 2) ∧
        ((modelMatch e.1 (v 2) (v 1) (v 0) (v 3) ∧ modelMatch e.2 (v 2) (v 1) (v 0) (v 4)) ∨
         (modelMatch e.2 (v 2) (v 1) (v 0) (v 3) ∧ modelMatch e.1 (v 2) (v 1) (v 0) (v 4)))) :=
    (values.retraction (fun _ => 2)).and
      (((lhs.retraction ![2,1,0,3]).and (rhs.retraction ![2,1,0,4])).or
        ((rhs.retraction ![2,1,0,3]).and (lhs.retraction ![2,1,0,4])))
  exact body.exs.exs.exs

variable (rules : List Equation)

def Step (old new : M) : Prop :=
  ∃ e ∈ rules, Row allowed e old new

theorem step_definable (values : 𝚺ᴬ₁-Predicate allowed) :
    𝚺ᴬ₁-Relation (Step allowed rules) := by
  unfold Step
  induction rules with
  | nil => simp [List.not_mem_nil]
  | cons e rest ih =>
    have head := row_definable allowed values e
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    definability

variable {allowed rules}

theorem Step.symm {s t : M} (run : Step allowed rules s t) : Step allowed rules t s := by
  obtain ⟨e,inTable,v,p,q,good,direction⟩ := run
  exact ⟨e,inTable,v,p,q,good,direction.elim (fun h => .inr h.symm) (fun h => .inl h.symm)⟩

theorem Step.context {s t : M} (run : Step allowed rules s t) (front rest : M) :
    Step allowed rules (contextWord front s rest) (contextWord front t rest) := by
  obtain ⟨e,inTable,v,p,q,good,direction⟩ := run
  refine ⟨e,inTable,v,appendVector front p,appendVector q rest,good,?_⟩
  simp only [modelMatch] at direction ⊢
  rcases direction with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply Or.inl
    simp [contextWord,appendVector_assoc]
  · apply Or.inr
    simp [contextWord,appendVector_assoc]

variable (allowed rules)

/-- The length and trace are internal to the model, not external Lean lists. -/
def Derives (old new : M) : Prop := ∃ n : M, Chain (Step allowed rules) n old new

theorem derives_definable (values : 𝚺ᴬ₁-Predicate allowed) :
    𝚺ᴬ₁-Relation (Derives allowed rules) := by
  have step := step_definable allowed rules values
  unfold Derives Chain
  definability

variable {allowed rules}

theorem Derives.refl (s : M) : Derives allowed rules s s := ⟨0,Chain.refl _ _⟩

theorem Derives.single {s t : M} (step : Step allowed rules s t) : Derives allowed rules s t :=
  ⟨1,Chain.single step⟩

theorem Derives.trans {s t u : M} (first : Derives allowed rules s t) (last : Derives allowed rules t u) :
    Derives allowed rules s u := by
  obtain ⟨n,path⟩ := first
  obtain ⟨m,rest⟩ := last
  exact ⟨n+m,path.trans rest⟩

theorem Derives.symm {s t : M} (run : Derives allowed rules s t) : Derives allowed rules t s := by
  obtain ⟨n,trace⟩ := run
  exact ⟨n,trace.reverse (fun _ _ => Step.symm)⟩

theorem Derives.context {s t : M} (run : Derives allowed rules s t) (front rest : M) :
    Derives allowed rules (contextWord front s rest) (contextWord front t rest) := by
  obtain ⟨n,trace⟩ := run
  let translate := fun v : M => contextWord front v rest
  have graph : 𝚺ᴬ₁-Function₁ translate := by unfold translate contextWord; definability
  exact ⟨n,Chain.map trace translate graph (fun _ _ step => Step.context step front rest)⟩

end CodedRewrite

def modelInstance (e : Equation) (old new : M) : Prop :=
  CodedRewrite.Row ModelSubstitution e old new

theorem modelInstance_definable (e : Equation) :
    𝚺ᴬ₁-Relation (modelInstance (M := M) e) :=
  CodedRewrite.row_definable _ modelSubstitution_definable e

/-- The standard equation table with the four closed-vector checks. -/
def ModelRewrite (old new : M) : Prop :=
  CodedRewrite.Step ModelSubstitution equations old new

theorem modelRewrite_definable : 𝚺ᴬ₁-Relation (ModelRewrite (M := M)) :=
  CodedRewrite.step_definable _ _ modelSubstitution_definable

theorem modelRewrite_symm {s t : M} (run : ModelRewrite s t) : ModelRewrite t s :=
  CodedRewrite.Step.symm run

theorem modelRewrite_context {s t : M} (run : ModelRewrite s t) (front rest : M) :
    ModelRewrite (contextWord front s rest) (contextWord front t rest) :=
  CodedRewrite.Step.context run front rest

def ModelDerives (old new : M) : Prop :=
  CodedRewrite.Derives ModelSubstitution equations old new

theorem modelDerives_definable : 𝚺ᴬ₁-Relation (ModelDerives (M := M)) :=
  CodedRewrite.derives_definable _ _ modelSubstitution_definable

theorem ModelDerives.refl (s : M) : ModelDerives s s :=
  CodedRewrite.Derives.refl s

theorem ModelDerives.single {s t : M} (step : ModelRewrite s t) : ModelDerives s t :=
  CodedRewrite.Derives.single step

theorem ModelDerives.trans {s t u : M} (first : ModelDerives s t) (last : ModelDerives t u) :
    ModelDerives s u :=
  CodedRewrite.Derives.trans first last

theorem ModelDerives.symm {s t : M} (run : ModelDerives s t) : ModelDerives t s :=
  CodedRewrite.Derives.symm run

theorem ModelDerives.context {s t : M} (run : ModelDerives s t) (front rest : M) :
    ModelDerives (contextWord front s rest) (contextWord front t rest) :=
  CodedRewrite.Derives.context run front rest

end OpenTuring.Equational.SearchProgram
