module
public import OpenTuring.Calculus.GuardedEquations.Search.Model.ModelInstructions
public import OpenTuring.Calculus.GuardedEquations.Search.Model.CodedRewrite
@[expose] public section

namespace OpenTuring.Equational.SearchProgram

variable {count : Nat} [RegisterLayout (Fin count)]

open OpenTuring.Calculus.RelationEquations OpenTuring.Compiler
open OpenTuring.Arithmetic.Machine.SourceWords
open OpenTuring.Arithmetic.Machine.SourceCantor
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem modelSlot_safe {values : M} (closed : ModelSubstitution values) (slot : Fin 4) :
    ClosedVector (bias slot : M) values.[(slot.val : M)] := by
  have cases : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · simpa [bias] using closed.2.1
  · change ClosedVector ((0 : Nat) : M) values.[((1 : Nat) : M)]
    simpa only [Nat.cast_zero,Nat.cast_one] using closed.2.2.1
  · change ClosedVector ((0 : Nat) : M) values.[((2 : Nat) : M)]
    simpa only [Nat.cast_zero,Nat.cast_ofNat] using closed.2.2.2.1
  · change ClosedVector ((3 : Nat) : M) values.[((3 : Nat) : M)]
    simpa only [Nat.cast_ofNat] using closed.2.2.2.2

structure RecipeState (s : (Store M (Fin count))) (n p mark dict : M) : Prop where
  scratch : Scratch s
  index : s np = n
  pending : s pl = p
  marker : s gues = mark
  dictionary : s dc = dict
  counter : s goal = 0
  frame : ClearedFrame s

end OpenTuring.Equational.SearchProgram
