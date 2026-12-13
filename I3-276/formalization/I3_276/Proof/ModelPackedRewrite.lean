module
public import I3_276.Proof.ModelPackedDictionary
public import I3_276.Proof.ModelRelabel
public import OpenTuring.Calculus.GuardedEquations.Search.Model.CodedRewrite

open OpenTuring.Arithmetic.CodedVector (appendVector appendVector_assoc)
open OpenTuring.Arithmetic.InternalTrace (Chain)
@[expose] public section

open OpenTuring

namespace I3_276.CodedPacked
open OpenTuring.Equational
open OpenTuring.Equational.SearchProgram (ClosedVector modelTemplate modelMatch contextWord modelMatch_definable contextWord_definable)
open OpenTuring.Calculus.RelationEquations
open OpenTuring.Arithmetic.Machine.SourceCantor
open OpenTuring.Calculus.RelationEquations.Guarded.Templates (Pattern equations)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- In the reference signature, a substitution is permitted when its four
physical relabelings are jointly read from one literal-layout dictionary. -/
def Substitution (v : M) : Prop :=
  ∃ word afterA, InternalDictionary.Choice word (fun i => ModelRelabel.word v.[(i.val : M)]) afterA

theorem substitution_definable : 𝚺ᴬ₁-Predicate (Substitution (M := M)) := by
  have closed := SearchProgram.closedVector_definable (M := M)
  have typed : ∀ v : M, Substitution v ↔
      ∃ w tail, InternalDictionary.Reads 0 (decodeRight w) (ModelRelabel.word v.[0]) tail ∧
      (∃ tb tc, InternalDictionary.Reads 0 (decodeRight (decodeLeft w)) (ModelRelabel.word v.[1]) tb ∧
        InternalDictionary.Reads 0 tb (ModelRelabel.word v.[2]) tc) ∧
      ∃ td, InternalDictionary.Reads 3 w (ModelRelabel.word v.[3]) td := by
    intro v
    constructor
    · rintro ⟨w,t,z⟩
      exact ⟨w,t,by simpa using z.first,by simpa using z.next,by simpa using z.fourth⟩
    · rintro ⟨w,t,h,k,q⟩
      exact ⟨w,t,by simpa using h,by simpa using k,by simpa using q⟩
  have ok : 𝚺ᴬ₁-Predicate (fun v : M =>
      ∃ w tail, InternalDictionary.Reads 0 (decodeRight w) (ModelRelabel.word v.[0]) tail ∧
      (∃ tb tc, InternalDictionary.Reads 0 (decodeRight (decodeLeft w)) (ModelRelabel.word v.[1]) tb ∧
        InternalDictionary.Reads 0 tb (ModelRelabel.word v.[2]) tc) ∧
      ∃ td, InternalDictionary.Reads 3 w (ModelRelabel.word v.[3]) td) := by
    unfold InternalDictionary.Reads
    definability
  exact ok.of_iff (fun x => (typed x))

def packedInstance (e : OpenTuring.Calculus.RelationEquations.Guarded.Templates.Equation) (old new : M) : Prop :=
  ∃ values front rest : M, Substitution values ∧
    ((modelMatch e.1 values front rest old ∧ modelMatch e.2 values front rest new) ∨
      (modelMatch e.2 values front rest old ∧ modelMatch e.1 values front rest new))

theorem packedInstance_definable (e : OpenTuring.Calculus.RelationEquations.Guarded.Templates.Equation) : 𝚺ᴬ₁-Relation (packedInstance (M := M) e) := by
  have values := substitution_definable (M := M)
  have lhs := modelMatch_definable (M := M) e.1
  have rhs := modelMatch_definable (M := M) e.2
  have body : 𝚺ᴬ₁.Definable (fun v : Fin 5 → M =>
      Substitution (v 2) ∧
        ((modelMatch e.1 (v 2) (v 1) (v 0) (v 3) ∧ modelMatch e.2 (v 2) (v 1) (v 0) (v 4)) ∨
         (modelMatch e.2 (v 2) (v 1) (v 0) (v 3) ∧ modelMatch e.1 (v 2) (v 1) (v 0) (v 4)))) :=
    (values.retraction (fun _ => 2)).and
      (((lhs.retraction ![2,1,0,3]).and (rhs.retraction ![2,1,0,4])).or
        ((rhs.retraction ![2,1,0,3]).and (lhs.retraction ![2,1,0,4])))
  exact body.exs.exs.exs

/-- A rewrite record includes both the context and the syntactic guard on
the fourth substitution. All witnesses may be internal arithmetic words. -/
def Rewrite (old new : M) : Prop :=
  ∃ e ∈ equations, packedInstance e old new

theorem rewrite_definable : 𝚺ᴬ₁-Relation (Rewrite (M := M)) := by
  have group (es : List OpenTuring.Calculus.RelationEquations.Guarded.Templates.Equation) :
      𝚺ᴬ₁-Relation (fun a b : M => ∃ e ∈ es, packedInstance e a b) := by
    induction es with
    | nil => simp [List.not_mem_nil]
    | cons e rest ih =>
      have head := packedInstance_definable (M := M) e
      have expand : (fun a b : M => ∃ x ∈ e :: rest, packedInstance x a b) =
          fun a b => packedInstance e a b ∨ ∃ x ∈ rest, packedInstance x a b := by
        funext a b
        apply propext
        constructor
        · rintro ⟨x,listed,val⟩
          rcases List.mem_cons.mp listed with rfl | member
          · exact Or.inl val
          · exact Or.inr ⟨x,member,val⟩
        · rintro (value | ⟨x,h,value⟩)
          · exact ⟨e,List.mem_cons_self,value⟩
          · exact ⟨x,List.mem_cons_of_mem _ h,value⟩
      rw [expand]
      definability
  exact group equations

theorem rewrite_symm {s t : M} (run : Rewrite s t) : Rewrite t s := by
  obtain ⟨e,inTable,v,p,q,good,direction⟩ := run
  exact ⟨e,inTable,v,p,q,good,direction.elim (fun h => .inr h.symm) (fun h => .inl h.symm)⟩

theorem rewrite_context {s t : M} (run : Rewrite s t) (front rest : M) :
    Rewrite (contextWord front s rest) (contextWord front t rest) := by
  obtain ⟨e,inTable,v,p,q,good,direction⟩ := run
  refine ⟨e,inTable,v,appendVector front p,appendVector q rest,good,?_⟩
  simp only [modelMatch] at direction
  simp only [modelMatch]
  rcases direction with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply Or.inl
    simp [contextWord,appendVector_assoc]
  · apply Or.inr
    simp [contextWord,appendVector_assoc]

def Derives (old new : M) : Prop := ∃ n : M, Chain Rewrite n old new

theorem derives_definable : 𝚺ᴬ₁-Relation (Derives (M := M)) := by
  have step := rewrite_definable (M := M)
  unfold Derives Chain
  definability

theorem Derives.refl (s : M) : Derives s s := ⟨0,Chain.refl _ _⟩

theorem Derives.single {s t : M} (step : Rewrite s t) : Derives s t :=
  ⟨1,Chain.single step⟩

theorem Derives.trans {s t u : M} (first : Derives s t) (last : Derives t u) :
    Derives s u := by
  obtain ⟨n,path⟩ := first
  obtain ⟨m,rest⟩ := last
  exact ⟨n+m,path.trans rest⟩

theorem Derives.symm {s t : M} (run : Derives s t) : Derives t s := by
  obtain ⟨n,trace⟩ := run
  exact ⟨n,trace.reverse (fun _ _ => rewrite_symm)⟩

theorem Derives.context {s t : M} (run : Derives s t) (front rest : M) :
    Derives (contextWord front s rest) (contextWord front t rest) := by
  obtain ⟨n,trace⟩ := run
  let translate := fun v : M => contextWord front v rest
  have graph : 𝚺ᴬ₁-Function₁ translate := by unfold translate contextWord; definability
  exact ⟨n,Chain.map trace translate graph (fun _ _ step => rewrite_context step front rest)⟩

end I3_276.CodedPacked
