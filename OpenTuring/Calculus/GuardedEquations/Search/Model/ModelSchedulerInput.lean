module
public import OpenTuring.Calculus.GuardedEquations.Search.Model.ModelContext
public import OpenTuring.Calculus.GuardedEquations.Search.Model.ModelTrie
public import OpenTuring.Calculus.GuardedEquations.Search.TrialInput
@[expose] public section

namespace OpenTuring.Equational.SearchProgram

variable {count : Nat} [RegisterLayout (Fin count)]

open OpenTuring.Calculus.RelationEquations OpenTuring.Compiler
open OpenTuring.Compiler.Source (coded_increments CodedLines inc clear ifZeroElseDecrement coded_clear coded_increment coded_ifZeroElseDecrement_positive coded_ifZeroElseDecrement_zero coded_transfer increase)
open OpenTuring.Arithmetic.Machine.SourceCantor
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

omit [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem modelScratch (s : Scheduler M) : Scratch s.store := by
  refine ⟨?_,?_,?_⟩ <;> simp [Scheduler.store,Store.set,np,pl,fr,tmp,expected,tok,u]

theorem coded_restart (s : Scheduler M) (empty : s.pending = 0) :
    restart.Runs .normal s.store.code (Scheduler.mk (s.index+1) s.index 4 s.scratchWord).store.code := by
  let copied := s.store.set pl (s.store pl + s.store np)
  let bumped := copied.set np (copied np + 1)
  let cleared := bumped.set fr 0
  have first : (copy np pl).Runs .normal s.store.code copied.code :=
    coded_copy (by simp) (by simp) (by simp) s.store (modelScratch s).auxiliaryEmpty
  have sequence : CodedLines [copy np pl,inc np,clear fr] s.store.code cleared.code :=
    .cons first (.cons (coded_increment np copied) (.cons (coded_clear fr bumped) (.nil _)))
  have raised := coded_increments fr 4 cleared
  have result : cleared.set fr (cleared fr+(4 : Nat)) =
      (Scheduler.mk (s.index+1) s.index 4 s.scratchWord).store := by
    funext r
    by_cases a : r = np <;> by_cases b : r = pl <;> by_cases c : r = fr <;>
      by_cases d : r = tmp <;>
      simp [cleared,bumped,copied,Scheduler.store,Store.set,a,b,c,d,np,pl,fr,tmp,empty]
  rw [result] at raised
  exact (sequence.append raised).block

theorem coded_begin (s : Scheduler M) :
    (ifZeroElseDecrement pl restart).Runs .normal s.store.code s.begin.store.code := by
  have queue : s.store pl = s.pending := by simp [Scheduler.store,Store.set,pl,tmp,fr,np]
  by_cases empty : s.pending = 0
  · simpa only [Scheduler.begin,empty,↓reduceIte] using
      coded_ifZeroElseDecrement_zero (queue.trans empty) (coded_restart s empty) (out := .normal) rfl
  · have run := coded_ifZeroElseDecrement_positive (s := s.store) (r := pl) (body := restart) (by rwa [queue])
    have out : s.store.set pl (s.store pl-1) = s.begin.store := by
      funext r
      by_cases a : r = np <;> by_cases b : r = pl <;> by_cases c : r = fr <;>
        by_cases d : r = tmp <;> simp [Scheduler.begin,empty,Scheduler.store,Store.set,
          a,b,c,d,np,pl,fr,tmp]
    rwa [out] at run

noncomputable def modelProduce (s : (Store M (Fin count))) : (Store M (Fin count)) :=
  ((s.set pl (decodeRight (s pl))).set gues (decodeLeft (s pl))).set lv (decodeLeft (s pl))

theorem coded_produce (s : (Store M (Fin count))) (ready : Scratch s) (zeroGuess : s gues = 0) (zeroBack : s lv = 0) :
    produce.Runs .normal s.code (modelProduce s).code := by
  let a := decodeLeft (s pl)
  let b := decodeRight (s pl)
  let mid := (s.set pl b).set tok a
  have split := coded_pop (src := pl) (dst := tok) (by simp) (by simp) (by simp) s
    ready.tokenEmpty ready.auxiliaryEmpty
  have move := coded_transfer tok [gues,lv] (by simp) (by simp) mid
  have selected : (increase [gues,lv] mid (mid tok)).set tok 0 = modelProduce s := by
    funext r
    by_cases p : r = pl <;> by_cases f : r = gues <;> by_cases h : r = lv <;>
      by_cases c : r = tok <;>
      simp [increase,modelProduce,mid,a,b,Store.set,p,f,h,c,pl,gues,lv,tok,
        ready.tokenEmpty,zeroGuess,zeroBack]
  rw [selected] at move
  exact Program.Runs.rightExit split move rfl

theorem model_context_front (s : (Store M (Fin count))) (a b g : M) (ready : Scratch s) :
    CodedFront s (contextState s 0 a b g) := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp [contextState,replaceFronts,Scratch.iff_fields,Store.set,goal,fr,lv,gues,np,pl,expected,tok,u,
      ready.expectedEmpty,ready.tokenEmpty,ready.auxiliaryEmpty]
  intro r outside
  simp [outside]

theorem coded_trialInput_total (s : Scheduler M) :
    ∃ t, CodedLines [ifZeroElseDecrement pl restart,produce,read goal,contextScan,read dc] s.store.code t.code ∧
      CodedFront s.begin.store t := by
  let staged := s.begin.store
  let proposal := modelProduce staged
  let loaded := (proposal.set pl (decodeRight (proposal pl))).set goal
    (proposal goal+decodeLeft (proposal pl))
  have produce := coded_produce staged (modelScratch s.begin)
    (by simp [staged,Scheduler.store,Store.set,np,pl,fr,tmp,gues])
    (by simp [staged,Scheduler.store,Store.set,np,pl,fr,tmp,lv])
  have ready₁ : Scratch proposal := by
    refine ⟨?_,?_,?_⟩ <;>
      simp [proposal,modelProduce,staged,Scheduler.store,Store.set,np,pl,fr,tmp,gues,lv,expected,tok,u]
  have readGoal := coded_read (dst := goal) (by simp) (by simp) proposal ready₁.tokenEmpty ready₁.auxiliaryEmpty
  have ready₂ : Scratch loaded := by
    simpa [Scratch.iff_fields,loaded,Store.set,pl,goal,expected,tok,u] using Scratch.iff_fields.mp ready₁
  obtain ⟨a,b,g,context⟩ := coded_context_total loaded ready₂
  let compared := contextState loaded 0 a b g
  have ready₃ := (model_context_front loaded a b g ready₂).scratch
  have readDict := coded_read (dst := dc) (by simp) (by simp) compared ready₃.tokenEmpty ready₃.auxiliaryEmpty
  let final := (compared.set pl (decodeRight (compared pl))).set dc
    (compared dc + decodeLeft (compared pl))
  have ready : Scratch final := by
    simpa [Scratch.iff_fields,final,Store.set,pl,dc,expected,tok,u] using Scratch.iff_fields.mp ready₃
  have pending₁ : proposal pl ≤ staged pl := by
    simpa [modelProduce,proposal,Store.set,pl,lv,gues] using (decodeValue_bounds (staged pl)).2
  have pending₂ : loaded pl ≤ proposal pl := by
    simpa [loaded,Store.set,pl,goal] using (decodeValue_bounds (proposal pl)).2
  have pending₃ : final pl ≤ compared pl := by
    simpa [final,Store.set,pl,dc] using (decodeValue_bounds (compared pl)).2
  have index : final np = staged np := by
    simp [final,compared,contextState,replaceFronts,loaded,proposal,modelProduce,
      Store.set,np,pl,dc,goal,fr,lv,gues]
  have frame : ∀ r, Unassigned r → final r = staged r := by
    intro r outside
    simp [final,compared,contextState,replaceFronts,loaded,proposal,modelProduce,
      Store.set,pl,dc,goal,fr,lv,gues,outside]
  exact ⟨final,.cons (coded_begin s) (.cons produce (.cons readGoal (.cons context (.cons readDict (.nil _))))),
    ready,index,pending₃.trans ((model_context_front loaded a b g ready₂).pending.trans
      (pending₂.trans pending₁)),frame⟩

end OpenTuring.Equational.SearchProgram
