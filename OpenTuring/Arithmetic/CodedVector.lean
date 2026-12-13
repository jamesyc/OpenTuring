module
public import Foundation.FirstOrder.Arithmetic.HFS.Vec

/-! Concatenation and definable pointwise maps of model-internal finite vectors. -/
@[expose] public section

namespace OpenTuring.Arithmetic.CodedVector

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def appendBlueprint : VecRec.Blueprint 1 where
  nil := .mkSigma “out suffix. out = suffix”
  adjoin := .mkSigma “out first rest previous suffix. !adjoinDef out first previous”

noncomputable def appendConstruction : VecRec.Construction M appendBlueprint where
  nil args := args 0
  adjoin (_ first _ previous) := first ∷ previous
  nil_defined := .mk fun v => by simp [appendBlueprint]
  adjoin_defined := .mk fun v => by simp [appendBlueprint]

/-- Concatenation of internal vectors. The vector may have a
nonstandard number of entries. -/
noncomputable def appendVector (front suffix : M) : M :=
  appendConstruction.result ![suffix] front

theorem appendVector_eval (out front suffix : M) :
    appendBlueprint.resultDef.val.Evalb ![out,front,suffix] ↔ out = appendVector front suffix := by
  exact appendConstruction.result_defined.iff

@[simp] theorem appendVector_nil (suffix : M) : appendVector 0 suffix = suffix := by
  simp [appendVector,appendConstruction]

@[simp] theorem appendVector_cons (head front suffix : M) :
    appendVector (head ∷ front) suffix = head ∷ appendVector front suffix := by
  simp [appendVector,appendConstruction]

@[definability] instance appendVector_definable : 𝚺ᴬ₁-Function₂ (appendVector (M := M)) :=
  (appendConstruction.result_defined (V := M)).to_definable

@[simp] theorem appendVector_empty_suffix (front : M) : appendVector front 0 = front := by
  induction front using adjoin_ISigma1.sigma1_succ_induction with
  | nil => simp
  | adjoin first rest ih => simp [ih]
  | hP => definability

theorem appendVector_assoc (a b c : M) :
    appendVector (appendVector a b) c = appendVector a (appendVector b c) := by
  induction a using adjoin_ISigma1.sigma1_succ_induction with
  | nil => simp
  | adjoin first rest ih => simp [ih]
  | hP => definability

@[simp] theorem appendVector_length (front back : M) :
    len (appendVector front back) = len front + len back := by
  induction front using adjoin_ISigma1.sigma1_succ_induction with
  | nil => simp
  | adjoin first rest ih => simp [ih,add_left_comm,add_comm]
  | hP => definability

/-- A pointwise map is specified by the graph of its action on one entry. -/
def mapBlueprint (graph : 𝚺ᴬ₁.Semisentence 2) : VecRec.Blueprint 0 where
  nil := .mkSigma “out. out = 0”
  adjoin := .mkSigma “out head rest prev. ∃ changed, !graph changed head ∧ !adjoinDef out changed prev”

variable {f : M → M} {graph : 𝚺ᴬ₁.Semisentence 2}

noncomputable def mapConstruction (defined : 𝚺ᴬ₁.DefinedFunction₁ f graph) :
    VecRec.Construction M (mapBlueprint graph) where
  nil _ := 0
  adjoin (_ head _ prev) := f head ∷ prev
  nil_defined := .mk fun v => by simp [mapBlueprint]
  adjoin_defined := .mk fun v => by simp [mapBlueprint, defined.iff]

noncomputable def map (defined : 𝚺ᴬ₁.DefinedFunction₁ f graph) (xs : M) : M :=
  (mapConstruction defined).result ![] xs

variable (defined : 𝚺ᴬ₁.DefinedFunction₁ f graph)

@[simp] theorem map_zero : map defined 0 = 0 := by simp [map, mapConstruction]

@[simp] theorem map_cons (x xs : M) : map defined (x ∷ xs) = f x ∷ map defined xs := by
  simp [map, mapConstruction]

@[definability] instance map_definable : 𝚺ᴬ₁-Function₁ (map defined) :=
  ((mapConstruction defined).result_defined (V := M)).to_definable

theorem map_append (a b : M) : map defined (appendVector a b) = appendVector (map defined a) (map defined b) := by
  induction a using adjoin_ISigma1.sigma1_succ_induction with
  | nil => simp
  | adjoin a as ih => simp [ih]
  | hP => definability

theorem map_length (a : M) : len (map defined a) = len a := by
  induction a using adjoin_ISigma1.sigma1_succ_induction with
  | nil => simp
  | adjoin a as ih => simp [ih]
  | hP => definability

theorem map_involutive (inv : Function.Involutive f) : Function.Involutive (map defined) := by
  intro a
  induction a using adjoin_ISigma1.sigma1_succ_induction with
  | nil => simp
  | adjoin a as ih => simp [ih, inv a]
  | hP => definability

end OpenTuring.Arithmetic.CodedVector
