module
import OpenTuring.Calculus.GuardedEquations.Search.Model.CodedRewrite

open OpenTuring.Equational.SearchProgram
open OpenTuring.Calculus.RelationEquations.Guarded.Templates (Equation equations)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
  {allowed : M → Prop} {rules : List Equation} {x y z : M}

-- Both sides use the same accepted substitution in the same context.
example (e : Equation) (v l r : M) (ok : allowed v) :
    CodedRewrite.Step allowed [e] (contextWord l (modelTemplate v e.1) r)
      (contextWord l (modelTemplate v e.2) r) :=
  ⟨e, List.mem_cons_self, v, l, r, ok, .inl ⟨rfl, rfl⟩⟩

example : ¬ CodedRewrite.Step (fun _ => False) rules x y := by
  rintro ⟨_, _, _, _, _, h, _⟩
  exact h

example : ¬ CodedRewrite.Step allowed [] x y := by
  rintro ⟨_, h, _⟩
  exact List.not_mem_nil h

example (h : CodedRewrite.Step allowed rules y x) (k : CodedRewrite.Derives allowed rules y z)
    (l r : M) : CodedRewrite.Derives allowed rules (contextWord l z r) (contextWord l x r) :=
  ((CodedRewrite.Derives.single h.symm).trans k).symm.context l r

example (h : 𝚺ᴬ₁-Predicate allowed) : 𝚺ᴬ₁-Relation (CodedRewrite.Derives allowed rules) :=
  CodedRewrite.derives_definable _ _ h

example : ModelDerives (M := M) = CodedRewrite.Derives ModelSubstitution equations := rfl
