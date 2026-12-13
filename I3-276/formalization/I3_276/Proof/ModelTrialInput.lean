module
public import I3_276.Proof.ModelTrials
@[expose] public section

open OpenTuring

namespace I3_276.Physical

open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed OpenTuring.Equational
open SearchProgram (contextWord)
open Enumeration (Choice RouteStep SelectorTree referenceTree selectorDepth selectReference)
open OpenTuring.Arithmetic.Machine.SourceWords
open OpenTuring.Arithmetic.Machine.SourceCantor
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def select (afterA code : M) : Choice × M := by
  classical
  exact selectReference (fun word => (decodeLeft word, decodeRight word))
    (fun value index => decide (value = (index : M))) (fun () => afterA) code

noncomputable def selectorCode (c : Choice) (tail : M) : M :=
  c.prefixPath.foldr (fun n v => pairValue (n : M) v) tail

theorem select_selectorCode (c : Choice) (afterA tail : M) (ok : SelectorAllows c afterA) :
    select afterA (selectorCode c tail) = (c,tail) := by
  classical
  cases c <;> simp_all [SelectorAllows,select,Except.toOption,selectorCode,Choice.prefixPath,Choice.route,RouteStep.digit,List.filterMap,
    selectReference,referenceTree,selectorDepth,OpenTuring.Compiler.Source.selectArm,decode_pairValue] <;> norm_num

/-- Interpretation of a concrete trial header and its two numeric fronts.
No execution premise is included. The two fronts must be consumed to exactly
the same numeric suffix. -/
def InputMatches (input old proposal residual : M) : Prop :=
  let context := decodeLeft (decodeRight input)
  let dict := decodeLeft (decodeRight (decodeRight input))
  let codes := decodeRight (decodeRight (decodeRight input))
  decodeLeft input = proposal ∧
    ∃ (c : Choice) (rev : Bool) (f : Fin 4 → M) (afterA prefixWord suffix : M),
      InternalDictionary.Choice dict f afterA ∧
      select afterA codes = (c,residual) ∧
      context = 2*len prefixWord+(rev.toNat : M) ∧
      let l := readWord f c.sides.1
      let r := readWord f c.sides.2
      old = emitVector prefixWord (emitVector (if rev then r else l) suffix) ∧
      proposal = emitVector prefixWord (emitVector (if rev then l else r) suffix)

theorem encode_trial {x y : M} (h : Trial x y) (rest : M) :
    ∃ input : M, InputMatches input (emitVector x 0) (emitVector y 0) rest := by
  obtain ⟨c,w,f,afterA,p,s,typed,ok,orient⟩ := h
  have selector := select_selectorCode c afterA rest ok
  have output (rev : Bool)
      (hx : x = contextWord p (if rev then readWord f c.sides.2 else readWord f c.sides.1) s)
      (hy : y = contextWord p (if rev then readWord f c.sides.1 else readWord f c.sides.2) s) :
      ∃ input : M, InputMatches input (emitVector x 0) (emitVector y 0) rest := by
    let hdr := pairValue (emitVector y 0) (pairValue (2*len p+(rev.toNat : M)) (pairValue w (selectorCode c rest)))
    refine ⟨hdr,?_⟩
    simp only [InputMatches,hdr,decode_pairValue,true_and]
    exact ⟨c,rev,f,afterA,p,emitVector s 0,typed,selector,rfl,
      by simp [hx,contextWord,emitVector_append],by simp [hy,contextWord,emitVector_append]⟩
  rcases orient with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact output false hx hy
  · exact output true hx hy

end I3_276.Physical
