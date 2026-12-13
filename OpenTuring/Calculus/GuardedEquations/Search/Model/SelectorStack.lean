module
public import OpenTuring.Calculus.GuardedEquations.Search.Model.SelectorValues
public import OpenTuring.Calculus.GuardedEquations.Search.Model.ModelFold
@[expose] public section

namespace OpenTuring.Equational.SearchProgram

open OpenTuring.Calculus.RelationEquations
open OpenTuring.Calibration (FilterLanguage FunctionSymbol functions functions_complete functions_distinct)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def stackTail (s : M) : M := π₂ (s-1)

@[simp] theorem stackTail_cons (head tail : M) : stackTail (head ∷ tail) = tail := by
  simp [stackTail,adjoin_def]

set_option maxHeartbeats 800000 in
theorem selectorApplication_definable {n : Nat} (f : FunctionSymbol n) :
    𝚺ᴬ_[2]-Function₁ (fun s : M => selectorApplication f (fun i => s.[(i.val : M)])) := by
  have localDef := selectorLocal_definable (M := M)
  have nodeDef := selectorNode_definable (M := M)
  have negDef : 𝚺ᴬ_[2]-Function₁ (selectorUnary (M := M) 3) := (selectorUnary_definable 3).of_lt (by decide)
  have convDef : 𝚺ᴬ_[2]-Function₁ (selectorUnary (M := M) 4) := (selectorUnary_definable 4).of_lt (by decide)
  have choiceDef : 𝚺ᴬ_[2]-Function₁ (selectorUnary (M := M) 1) := (selectorUnary_definable 1).of_lt (by decide)
  have nandDef : 𝚺ᴬ_[2]-Function₂ (selectorBinary (M := M) 3) := (selectorBinary_definable 3).of_lt (by decide)
  have prodDef : 𝚺ᴬ_[2]-Function₂ (selectorBinary (M := M) 4) := (selectorBinary_definable 4).of_lt (by decide)
  have meetDef : 𝚺ᴬ_[2]-Function₂ (selectorMeet (M := M)) := selectorMeet_definable.of_lt (by decide)
  cases f <;> change 𝚺ᴬ_[2].Definable (fun v : Fin 2 → M => v 0 = _) <;>
    simp only [selectorApplication,selectorComplement,selectorConverse,selectorChoice,selectorNand,selectorProduct,
      selectorCodedLocal,selectorCodedNode]
  case node =>
    have gn : 𝚺ᴬ_[2].DefinableFunction
        (fun v : Fin 1 → M => selectorNode (v 0).[0] (v 0).[1] (v 0).[2]) := by
      apply Bounding.HierarchySymbol.DefinableFunction₃.comp (F := selectorNode)
      all_goals definability
    have effect : 𝚺ᴬ_[2]-Function₁ (fun s : M => ⟪selectorNode s.[0] s.[1] s.[2],0⟫) :=
      Bounding.HierarchySymbol.DefinableFunction₂.comp (F := pair) (Γ := 𝚺) gn (.const 0)
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,Fin.val_zero,Fin.val_one,Fin.val_two] using effect
  all_goals definability

noncomputable def popStack : Nat → M → M
  | 0, s => s
  | n+1, s => popStack n (stackTail s)

theorem popStack_definable (n : Nat) : 𝚺ᴬ_[2]-Function₁ (popStack (M := M) n) := by
  have tailDef : 𝚺ᴬ_[2]-Function₁ (stackTail (M := M)) := by
    change 𝚺ᴬ_[2].Definable (fun v : Fin 2 → M => v 0 = stackTail (v 1))
    unfold stackTail
    definability
  induction n with
  | zero => change 𝚺ᴬ_[2]-Function₁ (fun s : M => s); definability
  | succ n ih =>
    exact Bounding.HierarchySymbol.DefinableFunction₁.comp (F := popStack n) tailDef

noncomputable def selectorStackApply {n : Nat} (f : FunctionSymbol n) (s : M) : M :=
  if (n : M) ≤ len s then selectorApplication f (fun i => s.[(i.val : M)]) ∷ popStack n s
  else selectorConstant .D ∷ s

theorem selectorStackApply_definable {n : Nat} (f : FunctionSymbol n) :
    𝚺ᴬ_[2]-Function₁ (selectorStackApply (M := M) f) := by
  let apply := fun s : M => selectorApplication f (fun i => s.[(i.val : M)])
  have applyDef : 𝚺ᴬ_[2]-Function₁ apply := selectorApplication_definable f
  have popDef := popStack_definable (M := M) n
  letI : 𝚺ᴬ_[2]-Function₂ (adjoin : M → M → M) := adjoin_definable.of_zero
  have effect : 𝚺ᴬ_[2].Definable (fun v : Fin 2 → M => v 0 = apply (v 1) ∷ popStack n (v 1)) :=
    Bounding.HierarchySymbol.DefinableFunction₂.comp (F := adjoin) (Γ := 𝚺) applyDef popDef
  have read : 𝚺ᴬ_[2].Definable (fun v : Fin 2 → M => (n : M) ≤ len (v 1)) := by definability
  have absent : 𝚺ᴬ_[2].Definable (fun v : Fin 2 → M => len (v 1) < (n : M)) := by definability
  have fallback : 𝚺ᴬ_[2].Definable (fun v : Fin 2 → M => v 0 = selectorConstant .D ∷ v 1) := by definability
  refine ((read.and effect).or (absent.and fallback)).of_iff (fun v => ?_)
  by_cases limit : (n : M) ≤ len (v 1)
  · simp [selectorStackApply,limit,apply,not_lt_of_ge limit]
  · simp [selectorStackApply,limit,apply,lt_of_not_ge limit]

noncomputable def filterToken {k : Nat} (f : FunctionSymbol k) : M :=
  ⟪(k : M),(⌜(show FilterLanguage.Func k from f)⌝ : M)⟫

def selectorSymbols : List (Σ n, FunctionSymbol n) :=
  (List.range 4).flatMap fun n => (functions n).map (Sigma.mk n)

theorem selectorSymbols_mem {n : Nat} (f : FunctionSymbol n) : Sigma.mk n f ∈ selectorSymbols := by
  have arity : n < 4 := by cases f <;> decide
  exact List.mem_flatMap.mpr ⟨n,List.mem_range.mpr arity,List.mem_map.mpr ⟨f,functions_complete f,rfl⟩⟩

theorem filterToken_injective :
    Function.Injective (fun f : Σ n, FunctionSymbol n => filterToken (M := M) f.2) := by
  rintro ⟨a,f⟩ ⟨b,g⟩ eq
  have sameArity : a = b := by
    have sizes := congrArg (fun x : M => π₁ x) eq
    simp only [filterToken,Arithmetic.pi₁_pair] at sizes
    exact_mod_cast sizes
  subst b
  have sameCode : (⌜(show FilterLanguage.Func a from f)⌝ : M) = ⌜(show FilterLanguage.Func a from g)⌝ := by
    have tags := congrArg (fun x : M => π₂ x) eq
    simpa only [filterToken,Arithmetic.pi₂_pair] using tags
  have equal : f = g := (quote_func_inj (L := FilterLanguage) (V := M) f g).mp sameCode
  subst g
  rfl

noncomputable def selectorSelect : List (Σ n, FunctionSymbol n) → M → M → M
  | [], _, stack => selectorConstant .D ∷ stack
  | f :: fs, token, stack =>
    if token = filterToken f.2 then selectorStackApply f.2 stack else selectorSelect fs token stack

theorem selectorSelect_at {n : Nat} (f : FunctionSymbol n) (symbols : List (Σ n, FunctionSymbol n))
    (listed : Sigma.mk n f ∈ symbols) (stack : M) :
    selectorSelect symbols (filterToken f) stack = selectorStackApply f stack := by
  induction symbols with
  | nil => simp at listed
  | cons head rest ih =>
    by_cases eq : filterToken (M := M) f = filterToken head.2
    · have same := filterToken_injective (M := M) (a₁ := Sigma.mk n f) (a₂ := head) eq
      subst head
      simp [selectorSelect]
    · have tail : Sigma.mk n f ∈ rest := (List.mem_cons.mp listed).resolve_left
        (fun same => eq (congrArg (fun r => filterToken r.2) same))
      simp [selectorSelect,eq,ih tail]

theorem selectorSelect_definable (symbols : List (Σ n, FunctionSymbol n)) :
    𝚺ᴬ_[2]-Function₂ (selectorSelect (M := M) symbols) := by
  induction symbols with
  | nil => change 𝚺ᴬ_[2].Definable (fun v : Fin 3 → M =>
      v 0 = (selectorConstant .D ∷ v 2)); definability
  | cons f rest ih =>
    have on : 𝚺ᴬ_[2].Definable (fun v : Fin 2 → M => v 0 = selectorStackApply f.2 (v 1)) :=
      selectorStackApply_definable f.2
    let p := fun v : Fin 3 → M => v 1 = filterToken f.2
    have positive : 𝚺ᴬ_[2].Definable p := by unfold p; definability
    have negative : 𝚺ᴬ_[2].Definable (fun v => ¬p v) := by unfold p; definability
    have fallback : 𝚺ᴬ_[2].Definable (fun v : Fin 3 → M => v 0 = selectorSelect rest (v 1) (v 2)) := ih
    have graph := (positive.and (on.retraction (![0,2] : Fin 2 → Fin 3))).or (negative.and fallback)
    refine graph.of_iff (fun v => ?_)
    by_cases eq : v 1 = (filterToken f.2 : M) <;> simp [p,selectorSelect,eq]

noncomputable def selectorFold (word stack : M) : M :=
  modelFold (selectorSelect selectorSymbols) (selectorSelect_definable selectorSymbols) word stack

theorem selectorFold_definable : 𝚺ᴬ_[2]-Function₂ (selectorFold (M := M)) :=
  modelFold_definable (selectorSelect_definable selectorSymbols)

@[simp] theorem selectorFold_nil (stack : M) : selectorFold 0 stack = stack :=
  modelFold_nil _ _

theorem selectorFold_cons {n : Nat} (f : FunctionSymbol n) (word stack : M) :
    selectorFold (filterToken f ∷ word) stack = selectorStackApply f (selectorFold word stack) := by
  simp only [selectorFold,modelFold_adjoin,selectorSelect_at f selectorSymbols (selectorSymbols_mem f)]

theorem selectorFold_append (a b stack : M) :
    selectorFold (OpenTuring.Arithmetic.CodedVector.appendVector a b) stack =
      selectorFold a (selectorFold b stack) :=
  modelFold_append _ _ _ _

end OpenTuring.Equational.SearchProgram
