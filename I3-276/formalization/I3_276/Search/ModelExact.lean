module
public import I3_276.Proof.ModelScheduler
public import I3_276.Search.ModelRows
public import I3_276.Search.ModelTotal
public import OpenTuring.Calculus.GuardedEquations.Search.Model.ExactInput
open OpenTuring (Store)

@[expose] public section

open OpenTuring
namespace I3_276.ModelSearch

open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed OpenTuring.Compiler
open Source (CodedLines)
open OpenTuring.Equational.SearchProgram
open OpenTuring.Arithmetic.Machine.SourceCantor OpenTuring.Arithmetic.Machine.SourceWords
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def RowExact : Prop :=
  ∀ (s : (Store M (Fin 12))), Scratch s → s goal = 0 → ∀ (f : Fin 4 → M) (afterA residual suffix : M)
    (c : Enumeration.Choice), InternalDictionary.Choice (s dc) f afterA →
    Physical.select afterA (s pl) = (c,residual) →
    s fr = emitVector (Physical.readWord f c.sides.1) suffix →
    s lv = emitVector (Physical.readWord f c.sides.2) suffix →
    ∃ t : (Store M (Fin 12)), (code Search.RowPaths.tree).Runs .normal s.code t.code ∧ Scratch t ∧
      t pl = residual ∧ t fr = suffix ∧ t lv = suffix ∧ t gues = s gues ∧
      t np = s np ∧ t 11 = s 11

theorem main_exact_of_row (rowExact : RowExact (M := M)) :
    ModelScheduler.Exact (M := M) ModelSearch.main := by
  intro s input old proposal residual matched ready previous
  obtain ⟨prop,c,rev,f,a,p,tail,captures,select,context,oldWord,newWord⟩ := matched
  let dictionary := decodeLeft (decodeRight (decodeRight input))
  let selectors := decodeRight (decodeRight (decodeRight input))
  let l := emitVector (Physical.readWord f c.sides.1) tail
  let r := emitVector (Physical.readWord f c.sides.2) tail
  let start := modelTrieInput s.begin proposal l r dictionary selectors
  have hdr : s.begin.pending = modelInput proposal (2*len p+(rev.toNat : M)) dictionary selectors := by
    rw [ready,←context,←prop]
    simp only [modelInput,dictionary,selectors,pairValue_decode]
  have one : s.begin.incumbent = emitVector p (if rev then r else l) := by
    cases rev <;> exact previous.trans oldWord
  have two : proposal = emitVector p (if rev then l else r) := by
    cases rev <;> exact newWord
  have first := coded_input_exact s proposal (if rev then r else l) (if rev then l else r)
    dictionary selectors p rev hdr one two
  have setup : CodedLines [Source.ifZeroElseDecrement pl restart,produce,read goal,contextScan,read dc]
      s.store.code start.code := by
    cases rev <;> simpa only [Bool.false_eq_true,↓reduceIte,start] using first
  have state : RecipeState start s.begin.index selectors proposal dictionary := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [start,modelTrieInput,Scheduler.store,Store.set,np,pl,fr,lv,goal,dc,gues,tmp,tok,expected,u,ClearedFrame,I3_276.Search.unassigned_iff]
  obtain ⟨t,row,clean,pending,left,right,guess,idx,unused⟩ := rowExact start state.scratch state.counter f
    a residual tail c (by simpa [start,modelTrieInput,Store.set,gues,dc,dictionary] using captures)
    (by simpa [start,modelTrieInput,Store.set,gues,dc,fr,lv,pl,selectors] using select)
    (by simp [start,modelTrieInput,l,Store.set,gues,dc,fr,lv])
    (by simp [start,modelTrieInput,r,Store.set,gues,dc,fr,lv])
  have run := assemble s setup row clean (unused.trans (state.frame 11 ((I3_276.Search.unassigned_iff 11).mpr rfl))) (idx.trans state.index)
  have marker : finalMark t = proposal := by
    simp only [finalMark,markedIf,left.trans right.symm,↓reduceIte,guess,state.marker]
  rw [marker,pending] at run
  exact ⟨t tmp,run⟩

theorem main_exact : ModelScheduler.Exact (M := M) ModelSearch.main :=
  main_exact_of_row run_selected

end I3_276.ModelSearch
