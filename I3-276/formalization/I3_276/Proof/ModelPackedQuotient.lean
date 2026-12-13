module
public import OpenTuring.Calculus.GuardedEquations.Search.Model.WordQuotient
public import I3_276.Proof.ModelPackedRewrite
public import OpenTuring.Calculus.RelationEquations.Guarded.Dictionary
public import OpenTuring.Calibration.Ground.SelectorCollapse
public import OpenTuring.Calculus.GuardedEquations.Search.Model.RowState

open OpenTuring.Arithmetic.CodedVector (appendVector appendVector_assoc appendVector_cons appendVector_empty_suffix appendVector_nil)
@[expose] public section

open OpenTuring

namespace I3_276.CodedPacked

open OpenTuring.Equational OpenTuring.Calculus.RelationEquations
open OpenTuring.Equational.SearchProgram (WordCongruence joinVectors_append modelTemplate modelApplication joinVectors ClosedVector closed_application contextWord modelMatch)
open OpenTuring.Arithmetic.Machine.SourceWords
open OpenTuring.Calculus.RelationEquations.Guarded.Templates (Pattern equations)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def wordCongruence (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : WordCongruence M where
  r := Derives
  iseqv := ⟨Derives.refl, Derives.symm, Derives.trans⟩
  context := Derives.context

abbrev ModelClass (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] := (wordCongruence M).ModelClass
abbrev ClosedClass (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] := (wordCongruence M).ClosedClass

abbrev modelClass := (wordCongruence M).modelClass

theorem modelClass_eq {a b : M} : modelClass a = modelClass b ↔ Derives a b :=
  (wordCongruence M).modelClass_eq

noncomputable abbrev modelAlgebra := (wordCongruence M).modelAlgebra

def ModelSafe (x : ModelClass M) : Prop :=
  ∃ t : M, ClosedVector 3 t ∧ modelClass t = x

theorem modelSafe_of_closed {a : M} (guard : ClosedVector 3 a) : ModelSafe (modelClass a) :=
  (wordCongruence M).modelSafe_of_closed guard

abbrev closedClass := (wordCongruence M).closedClass

noncomputable abbrev closedRep := (wordCongruence M).closedRep

theorem closedRep_valid (x : ClosedClass M) : ClosedVector 0 (closedRep x) :=
  (wordCongruence M).closedRep_valid x

@[simp] theorem closedRep_class (x : ClosedClass M) : modelClass (closedRep x) = x.val :=
  (wordCongruence M).closedRep_class x

noncomputable abbrev modelClosedAlgebra := (wordCongruence M).modelClosedAlgebra

theorem closedAlgebra_eval (v : Fin 4 → ClosedClass M) (p : Pattern) :
    ((modelClosedAlgebra (M := M)).eval v p).val = (modelAlgebra (M := M)).eval (Subtype.val ∘ v) p :=
  (wordCongruence M).closedAlgebra_eval v p

theorem modelAlgebra_eval (values : M) (p : Pattern) :
    (modelAlgebra (M := M)).eval (fun i => modelClass values.[(i.val : M)]) p =
      modelClass (modelTemplate values p) :=
  (wordCongruence M).modelAlgebra_eval values p

structure WordChoice (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  word : M
  afterA : M
  fields : Fin 4 → M
  typed : InternalDictionary.Choice word fields afterA

private theorem ordinary_closed (u : WordChoice M) (i : Fin 4) :
    ClosedVector 0 (ModelRelabel.word (u.fields i)) := by
  apply ModelRelabel.closed_map (Or.inl rfl)
  obtain ⟨_,_,b,c⟩ := u.typed.next
  obtain ⟨_,d⟩ := u.typed.fourth
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact u.typed.first.1
  · exact b.1
  · exact c.1
  · exact d.1.lower (Arithmetic.zero_le _)

private noncomputable def view (u : WordChoice M) (i : Fin 4) : ClosedClass M :=
  closedClass (ModelRelabel.word (u.fields i)) (ordinary_closed u i)

private noncomputable def packFour (f : Fin 4 → M) : M := ?[f 0,f 1,f 2,f 3]

private theorem packFour_read (f : Fin 4 → M) :
    (fun i : Fin 4 => (packFour f).[(i.val : M)]) = f := by
  funext i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have three : (3 : M) = 2+1 := by exact_mod_cast (show (3 : Nat) = 2+1 by decide)
  rcases cases with rfl | rfl | rfl | rfl <;>
    simp [packFour,three,nth_adjoin_succ]

private theorem row_on_view (e : OpenTuring.Calculus.RelationEquations.Guarded.Templates.Equation) (he : e ∈ equations) (u : WordChoice M) :
    Guarded.Dictionary.Row (modelClosedAlgebra (M := M)) e (view u) := by
  let v := packFour (ModelRelabel.word ∘ u.fields)
  have hv : ∀ i : Fin 4, v.[(i.val : M)] = ModelRelabel.word (u.fields i) :=
    fun i => congrFun (packFour_read (ModelRelabel.word ∘ u.fields)) i
  have typed : Substitution v := ⟨u.word,u.afterA, by
    have eq : (fun i : Fin 4 => ModelRelabel.word v.[(i.val : M)]) = u.fields :=
      funext fun i => (congrArg ModelRelabel.word (hv i)).trans (ModelRelabel.word_involution _)
    rw [eq]; exact u.typed⟩
  have assignment : Subtype.val ∘ view u = (fun i : Fin 4 => modelClass v.[(i.val : M)]) := by
    funext i
    exact congrArg modelClass (hv i).symm
  apply Subtype.ext
  rw [closedAlgebra_eval, closedAlgebra_eval, assignment, modelAlgebra_eval, modelAlgebra_eval]
  apply modelClass_eq.mpr
  exact Derives.single ⟨e,he,v,0,0,typed,Or.inl (by simp [modelMatch,contextWord])⟩

private theorem ordinary_values (a b c : ClosedClass M) :
    ∃ u : WordChoice M, view u 0 = a ∧ view u 1 = b ∧ view u 2 = c := by
  obtain ⟨w,d,p⟩ := InternalDictionary.ordinary_coverage
    (ModelRelabel.closed_map (Or.inl rfl) (closedRep_valid a))
    (ModelRelabel.closed_map (Or.inl rfl) (closedRep_valid b))
    (ModelRelabel.closed_map (Or.inl rfl) (closedRep_valid c)) 0
  let u : WordChoice M := ⟨w,0,![ModelRelabel.word (closedRep a),ModelRelabel.word (closedRep b),ModelRelabel.word (closedRep c),d],p⟩
  have recover (x : ClosedClass M) : modelClass (ModelRelabel.word (ModelRelabel.word (closedRep x))) = x.val :=
    (congrArg modelClass (ModelRelabel.word_involution _)).trans (closedRep_class x)
  exact ⟨u,Subtype.ext (recover a),Subtype.ext (recover b),Subtype.ext (recover c)⟩

private theorem guarded_values (d : ClosedClass M) (h : ModelSafe d.val) :
    ∃ u : WordChoice M, view u 3 = d := by
  obtain ⟨q,hq,eq⟩ := h
  obtain ⟨w,a,b,c,afterA,p⟩ := InternalDictionary.guarded_coverage (ModelRelabel.closed_map (Or.inr rfl) hq)
  let u : WordChoice M := ⟨w,afterA,![a,b,c,ModelRelabel.word q],p⟩
  exact ⟨u,Subtype.ext ((congrArg modelClass (ModelRelabel.word_involution _)).trans eq)⟩

theorem recovered_rows :
    (modelClosedAlgebra (M := M)).ModelsOn (ModelSafe ∘ Subtype.val) := by
  refine ⟨Guarded.Dictionary.Semantics.recover view (ModelSafe ∘ Subtype.val)
    ordinary_values guarded_values row_on_view, ?_⟩
  exact modelSafe_of_closed (closed_application 3 3 [] le_rfl (by simp))

/-- An unrestricted reference row may require several coupled rows. The
result is an internally finite derivation in the same arithmetic model. -/
theorem derives_of_modelRewrite {x y : M} (edge : SearchProgram.ModelRewrite x y) : Derives x y := by
  obtain ⟨e,he,v,front,rest,hv,orient⟩ := edge
  let val : Fin 4 → ClosedClass M := fun i =>
    closedClass v.[(i.val : M)] ((SearchProgram.modelSlot_safe hv i).lower (Arithmetic.zero_le _))
  have safe : ModelSafe (val 3).val := by
    apply modelSafe_of_closed
    simpa [SearchProgram.bias] using SearchProgram.modelSlot_safe hv 3
  have row := (recovered_rows (M := M)).equations e he (val 0) (val 1) (val 2) (val 3) safe
  have bySlots : NativeAlgebra.valuation (val 0) (val 1) (val 2) (val 3) = val :=
    (by
        funext i
        have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases cases with rfl | rfl | rfl | rfl <;> rfl)
  have equality := congrArg Subtype.val row
  rw [bySlots, closedAlgebra_eval, closedAlgebra_eval] at equality
  change (modelAlgebra (M := M)).eval (fun i : Fin 4 => modelClass v.[(i.val : M)]) e.1 =
    (modelAlgebra (M := M)).eval (fun i : Fin 4 => modelClass v.[(i.val : M)]) e.2 at equality
  rw [modelAlgebra_eval, modelAlgebra_eval] at equality
  have context := (modelClass_eq.mp equality).context front rest
  rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact context
  · exact context.symm

theorem derives_of_modelDerives {x y : M} (h : SearchProgram.ModelDerives x y) : Derives x y := by
  obtain ⟨n,trace⟩ := h
  have relation := derives_definable (M := M)
  exact OpenTuring.Arithmetic.InternalTrace.Chain.last_holds trace (Derives x) (by definability) (Derives.refl x)
    (fun _ _ before edge => before.trans (derives_of_modelRewrite edge))

/-- A coded collapse yields a packed-capture derivation. The witnesses in
this theorem may be nonstandard words and chains of nonstandard length. -/
theorem derives_of_selectorCollapse
    (collapse : (Calibration.TermWords.stagedAlgebra (M := M)).constant .D =
      Calibration.TermWords.stagedAlgebra.constant .J) :
    Derives (SearchProgram.selectorConst (M := M) 1) (SearchProgram.selectorConst 0) :=
  derives_of_modelDerives (SearchProgram.modelDerives_of_selectorCollapse collapse)

end I3_276.CodedPacked
