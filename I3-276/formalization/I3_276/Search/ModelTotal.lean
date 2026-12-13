module
public import I3_276.Search.ModelCapture
open OpenTuring (Store)

@[expose] public section

open OpenTuring
namespace I3_276.ModelSearch
open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed OpenTuring.Compiler
open OpenTuring.Equational.SearchProgram
open OpenTuring.Calculus.RelationEquations.Guarded.Templates (Instruction)
open I3_276.Search.RowPaths (Tree tree)
open Source (CodedLines coded_decrement_zero coded_decrement_positive)
open OpenTuring.Arithmetic.Machine.SourceCantor
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem test_zero {r : (Fin 12)} {p q : (Program (Fin 12))} {s : (Store M (Fin 12))} {t : M} (zero : s r = 0)
    (run : q.Runs .normal s.code t) : (branch r p q).Runs .normal s.code t :=
  Program.Runs.rightExit (Program.Runs.leftExit (coded_decrement_zero zero) rfl) run rfl

theorem test_pos {r : (Fin 12)} {p q : (Program (Fin 12))} {s : (Store M (Fin 12))} {t : M} (nz : s r ≠ 0)
    (run : p.Runs .normal (s.set r (s r-1)).code t) : (branch r p q).Runs .normal s.code t := by
  have take : (Source.break_ (Reg := Fin 12) 1).Runs (.escape 0) t t := ⟨rfl,rfl⟩
  exact Program.Runs.leftExit
    (Program.Runs.rightExit (coded_decrement_positive nz) (Program.Runs.rightExit run take rfl) rfl) rfl

theorem instruction_total (i : Instruction) (s : (Store M (Fin 12))) (clean : Scratch s) :
    ∃ t, (ModelSearch.instruction i).Runs .normal s.code t.code ∧ CodedFront s t := by
  cases i with
  | literal v => exact coded_instruction_total (.literal v) s clean
  | reverse => exact coded_instruction_total .reverse s clean
  | capture i =>
    obtain ⟨t,run,good,_,outside⟩ := scan_total s i clean
    exact ⟨t,run,good,outside np (by decide),le_of_eq (outside pl (by decide)),fun r unassigned => by
      have same := (I3_276.Search.unassigned_iff r).mp unassigned
      subst r
      exact outside 11 (by decide)⟩

theorem tree_total (ptr : Tree) (s : (Store M (Fin 12))) (clean : Scratch s) :
    ∃ t, (code ptr).Runs .normal s.code t.code ∧ CodedFront s t := by
  induction ptr generalizing s with
  | done => exact ⟨s,⟨rfl,rfl⟩,.refl s clean⟩
  | token i p ih =>
    obtain ⟨m,first,cf⟩ := instruction_total i s clean
    obtain ⟨t,tail,end_⟩ := ih m cf.scratch
    exact ⟨t,Program.Runs.rightExit first tail rfl,cf.trans end_⟩
  | read p ih =>
    let m := (s.set pl (decodeRight (s pl))).set goal (s goal+decodeLeft (s pl))
    have first := coded_read (dst := goal) (by decide) (by decide) s clean.tokenEmpty clean.auxiliaryEmpty
    have cf : CodedFront s m := by
      have scratchFields : s 10 = 0 ∧ s 9 = 0 ∧ s 7 = 0 := Scratch.iff_fields.mp clean
      refine ⟨?_,?_,?_,?_⟩ <;>
        simp [m,Scratch.iff_fields,Store.set,goal,pl,tok,expected,np,u,scratchFields, (decodeValue_bounds (s 1)).2, I3_276.Search.unassigned_iff]
    obtain ⟨t,tail,end_⟩ := ih m cf.scratch
    exact ⟨t,Program.Runs.rightExit first tail rfl,cf.trans end_⟩
  | test b x y ihx ihy =>
    let r : (Fin 12) := if b then tmp else goal
    by_cases z : s r = 0
    · obtain ⟨t,next,cf⟩ := ihy s clean
      exact ⟨t,test_zero z next,cf⟩
    · let m := s.set r (s r-1)
      have cf : CodedFront s m := by
        have scratchFields : s 10 = 0 ∧ s 9 = 0 ∧ s 7 = 0 := Scratch.iff_fields.mp clean
        cases b <;> refine ⟨?_,?_,?_,?_⟩ <;>
          simp [r,m,Scratch.iff_fields,Store.set,goal,tmp,pl,tok,expected,np,u,scratchFields, I3_276.Search.unassigned_iff]
      obtain ⟨t,next,end_⟩ := ihx m cf.scratch
      exact ⟨t,test_pos z next,cf.trans end_⟩

theorem assemble (s : Scheduler M) {prepared final : (Store M (Fin 12))}
    (input : CodedLines [Source.ifZeroElseDecrement pl restart,produce,read goal,contextScan,read dc] s.store.code prepared.code)
    (row : (code tree).Runs .normal prepared.code final.code) (ready : Scratch final)
    (unused : final 11 = 0) (index : final np = s.begin.index) :
    ModelSearch.main.Runs (trialFlow (finalMark final)) s.store.code
      (s.finish (final pl) (finalMark final) (final tmp)).store.code := by
  have before := (input.append (.cons row (.nil _))).append (coded_output final ready ((I3_276.Search.clearedFrame_iff final).mpr unused))
  have proper (x : M) : (trialFlow x).fromRight = some (trialFlow x) := by
    unfold trialFlow
    split <;> rfl
  rw [index] at before
  exact before.finish (coded_accept _ _ _ _) (proper _)

theorem main_total (s : Scheduler M) :
    (∃ t : M, ModelSearch.main.Runs .halt s.store.code t) ∨
      ∃ p ≤ s.begin.pending, ∃ mark scratchWord : M,
        ModelSearch.main.Runs .normal s.store.code (Scheduler.mk s.begin.index p mark scratchWord).store.code := by
  obtain ⟨prepared,input,first⟩ := coded_trialInput_total s
  obtain ⟨final,row,last⟩ := tree_total tree prepared first.scratch
  have front := first.trans last
  have index : final np = s.begin.index := by simpa [Scheduler.store,Store.set,np,pl,fr,tmp] using front.index
  have limit : final pl ≤ s.begin.pending := by simpa [Scheduler.store,Store.set,np,pl,fr,tmp] using front.pending
  have unused : final 11 = 0 := by simpa [Scheduler.store,Store.set,np,pl,fr,tmp] using front.frame 11 ((I3_276.Search.unassigned_iff 11).mpr rfl)
  have run := assemble s input row front.scratch unused index
  by_cases stop : finalMark final = 1
  · exact Or.inl ⟨_,by simpa only [trialFlow,stop,↓reduceIte] using run⟩
  · exact Or.inr ⟨final pl,limit,finalMark final,final tmp,by
      simpa only [trialFlow,Scheduler.finish,stop,↓reduceIte] using run⟩

end I3_276.ModelSearch
