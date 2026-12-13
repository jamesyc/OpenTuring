module
public import OpenTuring.Search.Arithmetic.ProgramRuns
public import OpenTuring.Compiler.Source
@[expose] public section

namespace OpenTuring.Compiler.Source

variable {count : Nat}


open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- A fixed source list of commands. Each command may run for an
arbitrary number of steps in the arithmetic model. -/
inductive CodedLines : List (Program (Fin count)) → M → M → Prop where
  | nil (state : M) : CodedLines [] state state
  | cons {p : (Program (Fin count))} {ps : List (Program (Fin count))} {a b c : M} :
    p.Runs .normal a b → CodedLines ps b c → CodedLines (p::ps) a c

theorem CodedLines.append {ps qs : List (Program (Fin count))} {a b c : M}
    (first : CodedLines ps a b) (last : CodedLines qs b c) : CodedLines (ps++qs) a c := by
  induction first with
  | nil => exact last
  | cons h _ ih => exact .cons h (ih last)

theorem CodedLines.block {ps : List (Program (Fin count))} {a b : M} (h : CodedLines ps a b) :
    (block ps).Runs .normal a b := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @cons p ps a middle ending first rest ih =>
    cases ps with
    | nil => cases rest; exact first
    | cons next tail => exact Program.Runs.rightExit first ih rfl

theorem CodedLines.finish {ps : List (Program (Fin count))} {a b : M} (before : CodedLines ps a b)
    {p : (Program (Fin count))} {out : Flow} {c : M} (after : p.Runs out b c)
    (proper : out.fromRight = some out) : (Source.block (ps ++ [p])).Runs out a c := by
  induction before with
  | nil => exact after
  | @cons head ps start middle last h _ ih =>
    have tail := ih after
    cases shape : ps ++ [p] with
    | nil => simp at shape
    | cons next rest =>
      change (Source.block (head :: (ps ++ [p]))).Runs out start c
      rw [shape] at tail ⊢
      exact .rightExit h tail proper

theorem coded_increments (r : (Fin count)) (amount : Nat) (s : (Store M (Fin count))) :
    CodedLines (List.replicate amount (inc r)) s.code (s.set r (s r+(amount : M))).code := by
  induction amount generalizing s with
  | zero =>
    simp only [List.replicate_zero,Nat.cast_zero,add_zero,Store.set_same]
    exact .nil _
  | succ n ih =>
    have rest := ih (s.set r (s r+1))
    rw [Store.get_set,Store.set_set,add_right_comm] at rest
    simpa only [List.replicate_succ,Nat.cast_succ,add_assoc,inc] using
      CodedLines.cons (Program.Runs.instruction (.inc r) s) rest

end OpenTuring.Compiler.Source
