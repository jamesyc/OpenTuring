module
public import I3_276.Proof.ModelPackedDictionary
public import I3_276.Proof.ModelRelabel
public import OpenTuring.Calculus.GuardedEquations.Search.Model.CodedRewrite

@[expose] public section

open OpenTuring

namespace I3_276.CodedPacked
open OpenTuring.Equational
open OpenTuring.Equational.SearchProgram (contextWord)
open OpenTuring.Arithmetic.Machine.SourceCantor
open OpenTuring.Calculus.RelationEquations.Guarded.Templates (Equation equations)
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

def packedInstance (e : Equation) (old new : M) : Prop :=
  SearchProgram.CodedRewrite.Row Substitution e old new

theorem packedInstance_definable (e : Equation) :
    𝚺ᴬ₁-Relation (packedInstance (M := M) e) :=
  SearchProgram.CodedRewrite.row_definable _ substitution_definable e

/-- The standard equation table with one joint physical dictionary witness. -/
def Rewrite (old new : M) : Prop :=
  SearchProgram.CodedRewrite.Step Substitution equations old new

theorem rewrite_definable : 𝚺ᴬ₁-Relation (Rewrite (M := M)) :=
  SearchProgram.CodedRewrite.step_definable _ _ substitution_definable

theorem rewrite_symm {s t : M} (run : Rewrite s t) : Rewrite t s :=
  SearchProgram.CodedRewrite.Step.symm run

theorem rewrite_context {s t : M} (run : Rewrite s t) (front rest : M) :
    Rewrite (contextWord front s rest) (contextWord front t rest) :=
  SearchProgram.CodedRewrite.Step.context run front rest

def Derives (old new : M) : Prop :=
  SearchProgram.CodedRewrite.Derives Substitution equations old new

theorem derives_definable : 𝚺ᴬ₁-Relation (Derives (M := M)) :=
  SearchProgram.CodedRewrite.derives_definable _ _ substitution_definable

theorem Derives.refl (s : M) : Derives s s :=
  SearchProgram.CodedRewrite.Derives.refl s

theorem Derives.single {s t : M} (step : Rewrite s t) : Derives s t :=
  SearchProgram.CodedRewrite.Derives.single step

theorem Derives.trans {s t u : M} (first : Derives s t) (last : Derives t u) :
    Derives s u :=
  SearchProgram.CodedRewrite.Derives.trans first last

theorem Derives.symm {s t : M} (run : Derives s t) : Derives t s :=
  SearchProgram.CodedRewrite.Derives.symm run

theorem Derives.context {s t : M} (run : Derives s t) (front rest : M) :
    Derives (contextWord front s rest) (contextWord front t rest) :=
  SearchProgram.CodedRewrite.Derives.context run front rest

end I3_276.CodedPacked
