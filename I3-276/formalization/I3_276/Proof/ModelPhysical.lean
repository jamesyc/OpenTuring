module
public import I3_276.Proof.ModelPackedQuotient
@[expose] public section

open OpenTuring

namespace I3_276.Physical

open OpenTuring.Calculus.RelationEquations OpenTuring.Equational
open SearchProgram (contextWord modelTemplate modelMatch selectorConst)
open OpenTuring.Arithmetic.Machine.SourceWords
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- One full row in the literal signature, with the four unmodified physical
tokens supplied jointly by the four scans of a single packed dictionary. -/
def FullRow (x y : M) : Prop :=
  ∃ (e : OpenTuring.Calculus.RelationEquations.Guarded.Templates.Equation) (_ : e ∈ OpenTuring.Calculus.RelationEquations.Guarded.Templates.equations) (w values afterA front rest : M),
    InternalDictionary.Choice w (fun i : Fin 4 => values.[(i.val : M)]) afterA ∧
    let a := modelMatch (Calculus.pattern e.1) values front rest
    let b := modelMatch (Calculus.pattern e.2) values front rest
    ((a x ∧ b y) ∨ (b x ∧ a y))

private theorem match_relabel (p : OpenTuring.Calculus.RelationEquations.Guarded.Templates.Pattern) {v front tail x : M}
    (h : modelMatch p v front tail x) :
    modelMatch (Calculus.pattern p) (ModelRelabel.mappedValues v)
      (ModelRelabel.word front) (ModelRelabel.word tail) (ModelRelabel.word x) := by
  unfold modelMatch contextWord at h ⊢
  simp only [h,ModelRelabel.word_append,ModelRelabel.word_template]

theorem fullRow_of_normalized {x y : M} (h : CodedPacked.Rewrite x y) :
    FullRow (ModelRelabel.word x) (ModelRelabel.word y) := by
  obtain ⟨e,he,v,front,tail,⟨w,afterA,typed⟩,orientation⟩ := h
  have same : (fun i : Fin 4 => (ModelRelabel.mappedValues v).[(i.val : M)]) =
      fun i : Fin 4 => ModelRelabel.word v.[(i.val : M)] := funext (ModelRelabel.mapped_get v)
  refine ⟨e,he,w,ModelRelabel.mappedValues v,afterA,ModelRelabel.word front,ModelRelabel.word tail,
    same.symm ▸ typed, ?_⟩
  rcases orientation with ⟨l,r⟩ | ⟨l,r⟩
  · exact Or.inl ⟨match_relabel _ l,match_relabel _ r⟩
  · exact Or.inr ⟨match_relabel _ l,match_relabel _ r⟩

theorem physical_full_chain_of_selectorCollapse
    (collapse : (Calibration.TermWords.stagedAlgebra (M := M)).constant .D =
      Calibration.TermWords.stagedAlgebra.constant .J) :
    ∃ n, OpenTuring.Arithmetic.InternalTrace.Chain FullRow n (selectorConst (M := M) 1) (selectorConst 0) := by
  obtain ⟨n,trace⟩ := CodedPacked.derives_of_selectorCollapse collapse
  have path := OpenTuring.Arithmetic.InternalTrace.Chain.map trace ModelRelabel.word ModelRelabel.word_definable
    (fun _ _ h => fullRow_of_normalized h)
  have one : ModelRelabel.word (selectorConst (M := M) 1) = selectorConst 1 := by
    simpa [selectorConst,Calculus.tag] using ModelRelabel.word_app (M := M) 1 []
  have zero : ModelRelabel.word (selectorConst (M := M) 0) = selectorConst 0 := by
    simpa [selectorConst,Calculus.tag] using ModelRelabel.word_app (M := M) 0 []
  exact ⟨n,by simpa only [one,zero] using path⟩

end I3_276.Physical
