module
public import OpenTuring.Calculus.GuardedEquations.Search.SearchInstructions
public import OpenTuring.Compiler.Dispatch
@[expose] public section

namespace OpenTuring.Equational.SearchProgram

variable {Reg : Type} [DecidableEq Reg] [RegisterLayout Reg]

open OpenTuring.Calculus.RelationEquations OpenTuring.Compiler
open OpenTuring.Compiler.Source (LineRuns selectBranch selectBranch_exists selectBranch_map selectBranch_mem selectBranch_exact dec_zero dec_pos run_break then_normal block)
open OpenTuring.Calculus.RelationEquations.Guarded.Templates (Instruction)

omit [RegisterLayout Reg] in
/-- Saturation follows the final branch and leaves any surplus selector
in the counter, including the shared goal counter. -/
theorem run_dispatchBy (counter : Reg) (ps : List (Program Reg)) (s : (Store Nat Reg))
    {p : (Program Reg)} {r : Nat} {t : (Store Nat Reg)}
    (chosen : selectBranch ps (s counter) = some (p,r))
    (run : Executes p (s.set counter r) .normal t) :
    Executes (dispatchBy counter ps) s .normal t := by
  induction ps generalizing s t p r with
  | nil => simp [selectBranch] at chosen
  | cons head ps ih =>
    cases ps with
    | nil =>
      simp only [selectBranch,Option.some.injEq,Prod.mk.injEq] at chosen
      obtain ⟨rfl,rfl⟩ := chosen
      rw [Store.set_same] at run
      exact run
    | cons following rest =>
      cases value : s counter with
      | zero =>
        simp only [value,selectBranch,Option.some.injEq,Prod.mk.injEq] at chosen
        obtain ⟨rfl,rfl⟩ := chosen
        have cleared : s.set counter 0 = s := by rw [← value, Store.set_same]
        rw [cleared] at run
        exact then_normal (.leftExit (dec_zero value) rfl) run
      | succ n =>
        let middle := s.set counter (s counter - 1)
        have selects : selectBranch (following :: rest) (middle counter) = some (p,r) := by
          have label : middle counter = n := by simp [middle,value]
          simpa only [value,selectBranch,label] using chosen
        have branch : Executes p (middle.set counter r) .normal t := by
          simpa only [middle,Store.set_set] using run
        have restRun := ih middle selects branch
        exact .leftExit (.rightExit (dec_pos (by omega))
          (.rightExit restRun (run_break 0 _) rfl) rfl) rfl

/-- These are the registers observed by a template instruction. Branch
selection may consume the proof suffix and alter either scratch counter. -/
structure FrontBounds (s t : (Store Nat Reg)) : Prop where
  left : t fr = s fr
  right : t lv = s lv
  dictionary : t dc = s dc
  marker : t gues = s gues
  word : t np = s np
  frame : ∀ r, Unassigned r → t r = s r

omit [DecidableEq Reg] in
theorem FrontBounds.refl (s : (Store Nat Reg)) : FrontBounds s s := ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩

omit [DecidableEq Reg] in
theorem FrontBounds.trans {s t u : (Store Nat Reg)} (st : FrontBounds s t) (tu : FrontBounds t u) :
    FrontBounds s u := ⟨tu.left.trans st.left,tu.right.trans st.right,tu.dictionary.trans st.dictionary,
      tu.marker.trans st.marker,tu.word.trans st.word,fun r outside => (tu.frame r outside).trans (st.frame r outside)⟩

theorem instruction_observe (i : Instruction) {s t : (Store Nat Reg)} (bounds : FrontBounds s t) :
    FrontBounds (instructionEffect i s) (instructionEffect i t) := by
  cases i <;> constructor <;>
    simp [instructionEffect,literalEffect,captureEffect,Store.set,fr,lv,dc,gues,np,goal,tmp,
      bounds.left,bounds.right,bounds.dictionary,bounds.marker,bounds.word]
  all_goals
    intro r outside
    simpa [instructionEffect,literalEffect,captureEffect,Store.set,fr,lv,gues,goal,tmp,outside] using bounds.frame r outside

theorem instruction_pending (i : Instruction) (s : (Store Nat Reg)) : instructionEffect i s pl = s pl := by
  cases i <;> simp [instructionEffect,literalEffect,captureEffect,Store.set,fr,lv,dc,gues,pl,goal,tmp]

theorem instruction_frame (i : Instruction) (s : Store Nat Reg) (r : Reg) (outside : Unassigned r) :
    instructionEffect i s r = s r := by
  cases i <;> simp [instructionEffect,literalEffect,captureEffect,Store.set,fr,lv,gues,goal,tmp,outside]

def instructionsEffect (is : List Instruction) (s : (Store Nat Reg)) : (Store Nat Reg) :=
  is.foldl (fun state i => instructionEffect i state) s

theorem instructions_observe (is : List Instruction) {s t : (Store Nat Reg)} (bounds : FrontBounds s t) :
    FrontBounds (instructionsEffect is s) (instructionsEffect is t) := by
  induction is generalizing s t with
  | nil => exact bounds
  | cons i rest ih => exact ih (instruction_observe i bounds)

theorem instructions_pending (is : List Instruction) (s : (Store Nat Reg)) :
    instructionsEffect is s pl = s pl := by
  induction is generalizing s with
  | nil => rfl
  | cons i rest ih =>
    change instructionsEffect rest (instructionEffect i s) pl = s pl
    rw [ih,instruction_pending]

theorem instructions_frame (is : List Instruction) (s : Store Nat Reg) (r : Reg) (outside : Unassigned r) :
    instructionsEffect is s r = s r := by
  induction is generalizing s with
  | nil => rfl
  | cons i rest ih =>
    change instructionsEffect rest (instructionEffect i s) r = s r
    rw [ih,instruction_frame i s r outside]

theorem instructions_run (is : List Instruction) (s : (Store Nat Reg)) (ready : Scratch s) :
    LineRuns (is.map instruction) s (instructionsEffect is s) ∧ Scratch (instructionsEffect is s) := by
  induction is generalizing s with
  | nil => exact ⟨.nil,ready⟩
  | cons i rest ih =>
    obtain ⟨tail,clean⟩ := ih (instructionEffect i s) (instruction_clean i s ready)
    exact ⟨.cons (run_instruction i s ready) tail,clean⟩

private theorem select_pending (x : Nat) : (OpenTuring.Encoding.Pairing.Cantor.unpair x).2 ≤ x := by
  simpa only [OpenTuring.Encoding.Pairing.Cantor.pair_unpair] using
    (OpenTuring.Encoding.Pairing.Cantor.right_le (OpenTuring.Encoding.Pairing.Cantor.unpair x).1 (OpenTuring.Encoding.Pairing.Cantor.unpair x).2)

structure Choice (keys : List (Option Instruction)) (branches : Option Instruction → List (Program Reg))
    (source : (Store Nat Reg)) where
  key : Option Instruction
  start : (Store Nat Reg)
  member : key ∈ keys
  scratch : Scratch start
  observed : FrontBounds source start
  pending : start pl ≤ source pl
  execute : ∀ {t : (Store Nat Reg)}, LineRuns (branches key) start t →
    LineRuns (choose keys branches) source t

/-- Interpret the two branch implementations at the physical counters.
No assumption is made about a saturated selector. -/
theorem choose_runs (keys : List (Option Instruction)) (branches : Option Instruction → List (Program Reg))
    (s : (Store Nat Reg)) (ready : Scratch s) (nonempty : keys ≠ []) :
    Nonempty (Choice keys branches s) := by
  cases keys with
  | nil => exact (nonempty rfl).elim
  | cons first remaining =>
    cases remaining with
    | nil => exact ⟨⟨first,s,List.mem_cons_self,ready,FrontBounds.refl s,Nat.le_refl _,fun run => run⟩⟩
    | cons second rest =>
      by_cases suffix : suffixFork (first::second::rest) = true
      · have restEmpty : rest = [] :=
          List.length_eq_zero_iff.mp (by simpa using suffixFork_length _ suffix)
        subst rest
        obtain ⟨key,value,found⟩ := selectBranch_exists [first,second] (s tmp) (by simp)
        let start := s.set tmp value
        have good : Scratch start := ⟨
          by simpa [start,Store.set,tmp,expected] using ready.expectedEmpty,
          by simpa [start,Store.set,tmp,tok] using ready.tokenEmpty,
          by simpa [start,Store.set,tmp,u] using ready.auxiliaryEmpty⟩
        have fields : FrontBounds s start := by
          constructor <;> simp [start,Store.set,tmp,fr,lv,dc,gues,np]
          intro r outside
          simp [outside]
        have number : start pl ≤ s pl := by simp [start,tmp,pl]
        have member : key ∈ [first, second] := selectBranch_mem found
        refine ⟨⟨key,start,member,good,fields,number,?_⟩⟩
        intro t run
        have branchEq := congrArg (Option.map fun (k,v) => (block (branches k),v)) found
        have branch := (selectBranch_map (block ∘ branches) [first,second] (s tmp)).trans branchEq
        have dispatch := run_dispatchBy tmp _ s branch run.block
        simpa only [choose,suffix,↓reduceIte,List.map_cons,List.map_nil,Function.comp_apply]
          using LineRuns.cons dispatch .nil
      · let field := OpenTuring.Encoding.Pairing.Cantor.unpair (s pl)
        let loaded := (s.set pl field.2).set goal (s goal+field.1)
        have read := run_read (target := goal) (by simp) (by simp) s
          ready.tokenEmpty ready.auxiliaryEmpty
        obtain ⟨key,value,found⟩ := selectBranch_exists (first::second::rest) (loaded goal) (by simp)
        let start := loaded.set goal value
        have good : Scratch start := ⟨
          by simpa [start,loaded,Store.set,goal,pl,expected] using ready.expectedEmpty,
          by simpa [start,loaded,Store.set,goal,pl,tok] using ready.tokenEmpty,
          by simpa [start,loaded,Store.set,goal,pl,u] using ready.auxiliaryEmpty⟩
        have fields : FrontBounds s start := by
          constructor <;> simp [start,loaded,Store.set,goal,pl,fr,lv,dc,gues,np]
          intro r outside
          simp [outside]
        have number : start pl ≤ s pl := by
          simpa [start,loaded,Store.set,goal,pl,field] using select_pending (s pl)
        refine ⟨⟨key,start,selectBranch_mem found,good,fields,number,?_⟩⟩
        intro t run
        have branchEq := congrArg (Option.map fun (k,v) => (block (branches k),v)) found
        have branch := (selectBranch_map (block ∘ branches) (first::second::rest) (loaded goal)).trans branchEq
        have dispatch := run_dispatchBy goal _ loaded branch run.block
        simpa only [choose,suffix,Bool.false_eq_true,↓reduceIte,dispatch,Function.comp_def] using
          LineRuns.cons read (LineRuns.cons dispatch .nil)

end OpenTuring.Equational.SearchProgram
