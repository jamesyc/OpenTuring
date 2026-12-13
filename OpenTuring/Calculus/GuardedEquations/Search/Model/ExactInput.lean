module
public import OpenTuring.Calculus.GuardedEquations.Search.Model.RowState
public import OpenTuring.Calculus.GuardedEquations.Search.Model.ModelSchedulerInput
@[expose] public section

namespace OpenTuring.Equational.SearchProgram

variable {count : Nat} [RegisterLayout (Fin count)]

open OpenTuring.Calculus.RelationEquations OpenTuring.Compiler
open OpenTuring.Compiler.Source (CodedLines ifZeroElseDecrement)
open OpenTuring.Arithmetic.Machine.SourceCantor
open OpenTuring.Arithmetic.Machine.SourceWords
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def modelInput (proposal context dictionary selectors : M) : M :=
  pairValue proposal (pairValue context (pairValue dictionary selectors))

noncomputable def modelTrieInput (s : Scheduler M) (proposal left right dictionary selectors : M) : (Store M (Fin count)) :=
  (((((s.store.set pl selectors).set fr left).set lv right).set dc dictionary).set gues proposal)

theorem coded_input_exact (s : Scheduler M) (proposal left right dictionary selectors prefixWord : M) (rev : Bool)
    (input : s.begin.pending = modelInput proposal (2*len prefixWord+(rev.toNat : M)) dictionary selectors)
    (before : s.begin.incumbent = emitVector prefixWord left)
    (after : proposal = emitVector prefixWord right) :
    CodedLines [ifZeroElseDecrement pl restart,produce,read goal,contextScan,read dc] s.store.code
      (modelTrieInput s.begin proposal (if rev then right else left) (if rev then left else right)
        dictionary selectors).code := by
  let B := s.begin
  let context := 2*len prefixWord+(rev.toNat : M)
  let first := ((B.store.set pl (pairValue context (pairValue dictionary selectors))).set gues proposal).set lv proposal
  have produce : SearchProgram.produce.Runs .normal B.store.code first.code := by
    have run := coded_produce B.store (modelScratch B)
      (by simp [B,Scheduler.store,Store.set,np,pl,fr,tmp,gues])
      (by simp [B,Scheduler.store,Store.set,np,pl,fr,tmp,lv])
    simpa [first,modelProduce,B,Scheduler.store,Store.set,np,pl,fr,tmp,input,modelInput,context,decode_pairValue]
      using run
  let loaded := (first.set pl (pairValue dictionary selectors)).set goal context
  have cleanFirst : Scratch first := by
    simpa [Scratch.iff_fields, first,Store.set,pl,gues,lv,expected,tok,u] using
      Scratch.iff_fields.mp (modelScratch B)
  have load : (read goal).Runs .normal first.code loaded.code := by
    have run := coded_read (dst := goal) (by simp) (by simp) first cleanFirst.tokenEmpty cleanFirst.auxiliaryEmpty
    simpa [loaded,first,Store.set,np,pl,fr,tmp,gues,lv,goal,Scheduler.store,decode_pairValue] using run
  have cleanLoaded : Scratch loaded := by
    simpa [Scratch.iff_fields,loaded,Store.set,pl,goal,expected,tok,u] using Scratch.iff_fields.mp cleanFirst
  let a := if rev then right else left
  let b := if rev then left else right
  let matched := contextState loaded 0 a b proposal
  have contextRun : contextScan.Runs .normal loaded.code matched.code := by
    have check : loaded goal = 2*len prefixWord+(rev.toNat : M) := Store.get_set ..
    have leftWord : loaded fr = emitVector prefixWord left := by
      simpa [loaded,first,Store.set,np,pl,fr,tmp,gues,lv,goal,Scheduler.store,B] using before
    have rightWord : loaded lv = emitVector prefixWord right := by
      simpa [loaded,first,Store.set,pl,goal,lv] using after
    have mark : loaded gues = proposal := by simp [loaded,first,Store.set,pl,goal,lv,gues]
    simpa only [matched,a,b,mark] using coded_context_shared loaded cleanLoaded prefixWord left right rev check leftWord rightWord
  have cleanMatched := (model_context_front loaded a b proposal cleanLoaded).scratch
  have loadDict := coded_read (dst := dc) (by simp) (by simp) matched cleanMatched.tokenEmpty cleanMatched.auxiliaryEmpty
  have exactStore : ((matched.set pl (decodeRight (matched pl))).set dc
      (matched dc+decodeLeft (matched pl))) = modelTrieInput B proposal a b dictionary selectors := by
    apply store_ext_roles
    · intro role
      cases role <;>
        simp [matched,contextState,replaceFronts,loaded,first,modelTrieInput,Scheduler.store,Store.set,
          np,pl,fr,tmp,gues,lv,goal,dc,decode_pairValue]
    · intro r outside
      simp [matched,contextState,replaceFronts,loaded,first,modelTrieInput,Scheduler.store,Store.set,
        np,pl,fr,tmp,gues,lv,goal,dc,outside]
  rw [exactStore] at loadDict
  exact .cons (coded_begin s) (.cons produce (.cons load (.cons contextRun (.cons loadDict (.nil _)))))

end OpenTuring.Equational.SearchProgram
