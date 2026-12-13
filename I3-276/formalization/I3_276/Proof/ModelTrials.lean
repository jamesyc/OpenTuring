module
public import I3_276.Proof.ModelPhysical
public import I3_276.Proof.SourceTrials
open OpenTuring.Arithmetic.CodedVector (appendVector appendVector_assoc)

@[expose] public section

open OpenTuring

namespace I3_276.Physical

open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed OpenTuring.Equational OpenTuring.Calculus.RelationEquations.Guarded.Templates
open Enumeration (Choice)
open SearchProgram (modelTemplate modelMatch contextWord modelApplication joinVectors selectorConst)
open OpenTuring.Arithmetic.Machine.SourceWords
open OpenTuring.Arithmetic.Machine.SourceCantor
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def readWord (f : Fin 4 → M) : List Instruction → M
  | [] => 0
  | .literal t :: rest => ⟪(t.arity : M), (t.tag : M)⟫ ∷ readWord f rest
  | .capture i :: rest => appendVector (f i) (readWord f rest)
  | .reverse :: rest => readWord f rest

theorem readWord_append (f : Fin 4 → M) (a b : List Instruction) :
    readWord f (a ++ b) = appendVector (readWord f a) (readWord f b) := by
  induction a with
  | nil => simp [readWord]
  | cons t ts ih => cases t <;> simp [readWord,ih,appendVector_assoc]

theorem readWord_template (v : M) (p : Pattern) :
    readWord (fun i : Fin 4 => v.[(i.val : M)]) p.instructions = modelTemplate v p := by
  induction p <;> simp_all [readWord,OpenTuring.Rewriting.GuardedPattern.instructions,modelTemplate,modelApplication,joinVectors,readWord_append]

/-- The identity/associativity fork reads the residual raw word of slot 0. -/
def SelectorAllows : Choice → M → Prop
  | .identity, n => n = 0
  | .assoc, n => n ≠ 0
  | _, _ => True

/-- Exactly the pair of instruction prefixes in the compiled trie, with the
unread common vector left on both sides. All witnesses are model numbers. -/
def Trial (x y : M) : Prop :=
  ∃ (c : Choice) (w : M) (f : Fin 4 → M) (afterA front tail : M),
    InternalDictionary.Choice w f afterA ∧ SelectorAllows c afterA ∧
    let lhs := contextWord front (readWord f c.sides.1) tail
    let rhs := contextWord front (readWord f c.sides.2) tail
    ((x = lhs ∧ y = rhs) ∨ (x = rhs ∧ y = lhs))

private theorem trial_symm {x y : M} (h : Trial x y) : Trial y x := by
  obtain ⟨c,w,f,t,p,q,choice,ok,h⟩ := h
  exact ⟨c,w,f,t,p,q,choice,ok,h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩

private theorem fullChoice {c : Choice} (uncut : c.dropCount = 0) (v w afterA pre tail : M)
    (typ : InternalDictionary.Choice w (fun i : Fin 4 => v.[(i.val : M)]) afterA)
    (allowed : SelectorAllows c afterA) :
    Trial (contextWord pre (modelTemplate v (Calculus.pattern c.equation.1)) tail)
      (contextWord pre (modelTemplate v (Calculus.pattern c.equation.2)) tail) := by
  refine ⟨c,w,_,afterA,pre,tail,typ,allowed,Or.inl ?_⟩
  simp [Enumeration.Choice.sides,uncut,readWord_template]

private theorem chooseFirst {a : M} (ha : SearchProgram.ClosedVector 0 a) (selector : M) :
    ∃ w f, InternalDictionary.Choice w f selector ∧ f 0 = a := by
  obtain ⟨w,d,h⟩ := InternalDictionary.ordinary_coverage ha ha ha selector
  exact ⟨w,![a,a,a,d],h,rfl⟩

private theorem rightId (v w afterA pre tail : M)
    (typ : InternalDictionary.Choice w (fun i : Fin 4 => v.[(i.val : M)]) afterA) :
    Trial (contextWord pre (modelTemplate v (Calculus.pattern right_identity.1)) tail)
      (contextWord pre (modelTemplate v (Calculus.pattern right_identity.2)) tail) := by
  obtain ⟨z,f,typed,first⟩ := chooseFirst typ.first.1 0
  refine ⟨.identity,z,f,0,pre,tail,typed,rfl,Or.inl ?_⟩
  change _ = contextWord pre (readWord f [.literal ⟨2,4⟩,.capture 0,.literal ⟨0,4⟩]) tail ∧
    _ = contextWord pre (readWord f [.capture 0]) tail
  simp [readWord,modelTemplate,Calculus.pattern, OpenTuring.Calculus.RelationEquations.Guarded.Relabel.pattern,OpenTuring.Calculus.RelationEquations.Guarded.Templates.right_identity,OpenTuring.Calculus.RelationEquations.Guarded.Templates.product,
    OpenTuring.Calculus.RelationEquations.Guarded.Templates.a,OpenTuring.Calculus.RelationEquations.Guarded.Templates.I,Calculus.tag,modelApplication,joinVectors,first]

private theorem assoc (v w afterA pre tail : M)
    (typ : InternalDictionary.Choice w (fun i : Fin 4 => v.[(i.val : M)]) afterA) :
    Trial (contextWord pre (modelTemplate v (Calculus.pattern product_assoc.1)) tail)
      (contextWord pre (modelTemplate v (Calculus.pattern product_assoc.2)) tail) := by
  obtain ⟨z,f,typed,first⟩ := chooseFirst typ.first.1 1
  let remain := appendVector v.[1] (appendVector v.[2] tail)
  refine ⟨.assoc,z,f,1,pre,remain,typed,by exact Arithmetic.one_ne_zero,Or.inl ?_⟩
  change _ = contextWord pre (readWord f [.literal ⟨2,4⟩,.capture 0,.literal ⟨2,4⟩]) remain ∧
    _ = contextWord pre (readWord f [.literal ⟨2,4⟩,.literal ⟨2,4⟩,.capture 0]) remain
  simp [readWord,modelTemplate,Calculus.pattern, OpenTuring.Calculus.RelationEquations.Guarded.Relabel.pattern,OpenTuring.Calculus.RelationEquations.Guarded.Templates.product_assoc,OpenTuring.Calculus.RelationEquations.Guarded.Templates.product,
    OpenTuring.Calculus.RelationEquations.Guarded.Templates.a,OpenTuring.Calculus.RelationEquations.Guarded.Templates.b,OpenTuring.Calculus.RelationEquations.Guarded.Templates.c,Calculus.tag,modelApplication,joinVectors,first,
    contextWord,remain,appendVector_assoc]

private theorem converseNand (v w afterA pre tail : M)
    (typ : InternalDictionary.Choice w (fun i : Fin 4 => v.[(i.val : M)]) afterA) :
    Trial (contextWord pre (modelTemplate v (Calculus.pattern converse_nand.1)) tail)
      (contextWord pre (modelTemplate v (Calculus.pattern converse_nand.2)) tail) := by
  let f := fun i : Fin 4 => v.[(i.val : M)]
  let remain := appendVector v.[1] tail
  refine ⟨.converse,w,f,afterA,pre,remain,typ,trivial,Or.inl ?_⟩
  change _ = contextWord pre (readWord f [.literal ⟨2,3⟩,.literal ⟨1,4⟩,.capture 0,.literal ⟨1,4⟩]) remain ∧
    _ = contextWord pre (readWord f [.literal ⟨1,4⟩,.literal ⟨2,3⟩,.capture 0]) remain
  simp [readWord,modelTemplate,Calculus.pattern, OpenTuring.Calculus.RelationEquations.Guarded.Relabel.pattern,OpenTuring.Calculus.RelationEquations.Guarded.Templates.converse_nand,OpenTuring.Calculus.RelationEquations.Guarded.Templates.nand,OpenTuring.Calculus.RelationEquations.Guarded.Templates.converse,
    OpenTuring.Calculus.RelationEquations.Guarded.Templates.a,OpenTuring.Calculus.RelationEquations.Guarded.Templates.b,Calculus.tag,modelApplication,joinVectors,f,contextWord,remain,appendVector_assoc]

theorem trial_of_fullRow {x y : M} (h : FullRow x y) : Trial x y := by
  obtain ⟨e,he,w,v,afterA,pre,tail,typed,orientation⟩ := h
  suffices forward : Trial (contextWord pre (modelTemplate v (Calculus.pattern e.1)) tail)
        (contextWord pre (modelTemplate v (Calculus.pattern e.2)) tail) by
    rcases orientation with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact forward
    · exact trial_symm forward
  simp only [equations,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact converseNand _ _ _ _ _ typed
  · exact rightId _ _ _ _ _ typed
  · exact fullChoice (c := .bundle) rfl _ _ _ _ _ typed trivial
  · exact fullChoice (c := .stage) rfl _ _ _ _ _ typed trivial
  · exact fullChoice (c := .boolL) rfl _ _ _ _ _ typed trivial
  · exact assoc _ _ _ _ _ typed
  · exact fullChoice (c := .domain) rfl _ _ _ _ _ typed trivial
  · exact fullChoice (c := .boolR) rfl _ _ _ _ _ typed trivial
  · exact fullChoice (c := .closure) rfl _ _ _ _ _ typed trivial
  · exact fullChoice (c := .seed) rfl _ _ _ _ _ typed trivial

theorem trial_chain_of_selectorCollapse
    (collapse : (Calibration.TermWords.stagedAlgebra (M := M)).constant .D =
      Calibration.TermWords.stagedAlgebra.constant .J) :
    ∃ n, OpenTuring.Arithmetic.InternalTrace.Chain Trial n (selectorConst (M := M) 1) (selectorConst 0) := by
  obtain ⟨n,chain⟩ := physical_full_chain_of_selectorCollapse collapse
  have identity : 𝚺ᴬ₁-Function₁ (fun x : M => x) := by definability
  exact ⟨n,OpenTuring.Arithmetic.InternalTrace.Chain.map chain _ identity (fun _ _ edge => trial_of_fullRow edge)⟩

end I3_276.Physical
