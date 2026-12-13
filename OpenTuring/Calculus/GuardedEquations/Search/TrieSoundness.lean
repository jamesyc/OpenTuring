module
public import OpenTuring.Calculus.GuardedEquations.Search.TrieSelection
@[expose] public section

namespace OpenTuring.Equational.SearchProgram

variable {Reg : Type} [DecidableEq Reg] [RegisterLayout Reg]

open OpenTuring.Calculus.RelationEquations OpenTuring.Compiler
open OpenTuring.Compiler.Source (LineRuns)
open OpenTuring.Compiler.Source.PrefixTree
open OpenTuring.Calculus.RelationEquations.Guarded.Templates (Instruction)

structure TrieResult (fuel : Nat) (table : List (List Instruction))
    (covers : ∀ row ∈ table, row.length < fuel) (s : (Store Nat Reg)) where
  row : List Instruction
  finish : (Store Nat Reg)
  listed : row ∈ table
  executed : LineRuns (trie fuel table covers) s finish
  scratch : Scratch finish
  observed : FrontBounds (instructionsEffect row s) finish
  pending : finish pl ≤ s pl

/-- Every execution constructed by the compiled trie comes from one of
its declared templates. An out-of-range selector can only saturate at
a declared branch, and the selected scratch counters cannot change the
proof fronts. -/
theorem trie_runs (fuel : Nat) (table : List (List Instruction)) (s : (Store Nat Reg))
    (ready : Scratch s) (nonempty : table ≠ [])
    (covers : ∀ row ∈ table, row.length < fuel) :
    Nonempty (TrieResult fuel table covers s) := by
  induction fuel generalizing table s with
  | zero =>
    cases table with
    | nil => exact (nonempty rfl).elim
    | cons w words =>
      exact (Nat.not_lt_zero _ (covers w List.mem_cons_self)).elim
  | succ fuel ih =>
    cases table with
    | nil => exact (nonempty rfl).elim
    | cons first remaining =>
      cases remaining with
      | nil =>
        obtain ⟨run,clean⟩ := instructions_run first s ready
        refine ⟨⟨first,instructionsEffect first s,List.mem_cons_self,run,clean,
          FrontBounds.refl _,?_⟩⟩
        simpa only [instructions_pending] using Nat.le_refl (s pl)
      | cons second rest =>
        let table := first :: second :: rest
        let keys := wordKeys table
        let compile := fun key : Option Instruction => match key with
          | none => []
          | some i => instruction i :: trie fuel (wordTails (some i) table) (wordTails_fit covers i)
        have compiled : trie (fuel + 1) table covers = choose keys compile := by
          simp only [trie, table, keys, compile, compileWordsWithin_branch]
          congr 1
          funext key
          cases key <;> rfl
        have keysExist : keys ≠ [] := by
          have given : first.head? ∈ keys := by
            unfold keys wordKeys
            exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨first,List.mem_cons_self,rfl⟩)
          exact fun empty => by simp [empty] at given
        obtain ⟨choice⟩ := choose_runs keys compile s ready keysExist
        cases key : choice.key with
        | none =>
          have listed : none ∈ wordKeys table := key ▸ choice.member
          obtain ⟨row,mem,noHead⟩ := wordKey_mem listed
          have empty : row = [] := List.head?_eq_none_iff.mp noHead
          subst row
          have branch : LineRuns (compile choice.key) choice.start choice.start := by
            rw [key]
            exact .nil
          exact ⟨⟨[],choice.start,mem,compiled.symm ▸ choice.execute branch,
            choice.scratch,choice.observed,choice.pending⟩⟩
        | some i =>
          let tail := wordTails (some i) table
          let middle := instructionEffect i choice.start
          have listed : some i ∈ wordKeys table := key ▸ choice.member
          have notEmpty : tail ≠ [] := by
            obtain ⟨row,mem,head⟩ := wordKey_mem listed
            have fits : row.tail ∈ tail := by
              apply List.mem_map.mpr
              exact ⟨row,List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr head⟩,rfl⟩
            exact fun impossible => by simp [impossible] at fits
          have length (row : List Instruction) (listed : row ∈ tail) : row.length < fuel := by
            have known := covers (i::row) (wordTail_mem listed)
            simp only [List.length_cons] at known
            omega
          obtain ⟨suffix⟩ := ih tail middle (instruction_clean i choice.start choice.scratch) notEmpty length
          have branch : LineRuns (compile choice.key) choice.start suffix.finish := by
            rw [key]
            exact .cons (run_instruction i choice.start choice.scratch) suffix.executed
          have view := (instructions_observe suffix.row (instruction_observe i choice.observed)).trans suffix.observed
          have pending := suffix.pending
          change suffix.finish pl ≤ instructionEffect i choice.start pl at pending
          rw [instruction_pending] at pending
          exact ⟨⟨i :: suffix.row,suffix.finish,wordTail_mem suffix.listed,
            compiled.symm ▸ choice.execute branch,
            suffix.scratch,view,Nat.le_trans pending choice.pending⟩⟩

end OpenTuring.Equational.SearchProgram
