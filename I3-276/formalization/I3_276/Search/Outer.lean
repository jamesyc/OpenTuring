module
public import I3_276.Search.PrimitiveReplay
public import I3_276.Search.Layout
public import OpenTuring.Calculus.GuardedEquations.Search.TrialOutput
open OpenTuring (Store)

@[expose] public section

open OpenTuring
namespace I3_276.Search

open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed
open OpenTuring.Compiler (Executes)
open OpenTuring.Equational.SearchProgram (Scheduler TrialHeader TrieInput Scratch contextResult)

/-- One or more transfers between named blocks are composed at the store level. -/
inductive Visits : Label → (Store Nat (Fin 12)) → Label → (Store Nat (Fin 12)) → Prop
  | refl (l s) : Visits l s l s
  | next : Runs (program l) s (.go k) t → Visits k t m v → Visits l s m v

theorem Visits.trans {a s b t d v} (p : Visits a s b t) (q : Visits b t d v) : Visits a s d v := by
  induction p with
  | refl => exact q
  | next h _ ih => exact .next h (ih q)

theorem Visits.refines {a s b t c} (placed : ∀ l, Layout c (program l) (labelPC l) c.size)
    (v : Visits a s b t) : Path c (stateOf (labelPC a) s) (stateOf (labelPC b) t) := by
  induction v with
  | refl => exact .refl _
  | next h _ ih => exact (runs_refine h (placed _) : Path _ _ _).trans ih

theorem append_normal {ps qs s t v out} (h : Runs (.seq ps) s .normal t)
    (k : Runs (.seq qs) t out v) : Runs (.seq (ps ++ qs)) s out v := by
  induction ps generalizing s with
  | nil => cases h; exact k
  | cons p ps ih =>
    cases h with
    | cons head tail => exact .cons head (ih tail)
    | consExit ex _ => exact (ex rfl).elim

theorem context_to_rows (n : Nat) (rev : Bool) (s : (Store Nat (Fin 12))) (clean : Scratch s)
    (code : s OpenTuring.Equational.SearchProgram.goal = 2*n + rev.toNat) :
    Visits .context s .rows (contextResult n rev s) := by
  induction n generalizing s with
  | zero =>
    cases rev with
    | false =>
      have empty : s OpenTuring.Equational.SearchProgram.goal = 0 := by simpa using code
      have same : contextResult 0 false s = s := by
        simp only [contextResult,OpenTuring.Compiler.Source.prefixSummary,OpenTuring.Equational.SearchProgram.markedIf,Bool.false_eq_true,↓reduceIte,← empty,Store.set_same]
      rw [same]
      exact .next (.zero empty (.go _ _)) (.refl _ _)
    | true =>
      have one : s OpenTuring.Equational.SearchProgram.goal = 1 := by simpa using code
      let middle := s.set OpenTuring.Equational.SearchProgram.goal 0
      have decr : debit s goal = middle := by change s.set OpenTuring.Equational.SearchProgram.goal (s OpenTuring.Equational.SearchProgram.goal - 1) = _; rw [one]
      have stop : middle OpenTuring.Equational.SearchProgram.goal = 0 := Store.get_set _ _ _
      have swap := OpenTuring.Equational.SearchProgram.run_exchange middle (by simpa [middle,Store.set,OpenTuring.Equational.SearchProgram.goal,OpenTuring.Equational.SearchProgram.u] using clean.auxiliaryEmpty)
      have eq : (middle.set OpenTuring.Equational.SearchProgram.fr (middle OpenTuring.Equational.SearchProgram.lv)).set OpenTuring.Equational.SearchProgram.lv (middle OpenTuring.Equational.SearchProgram.fr) = contextResult 0 true s := by
        funext i
        by_cases x : i = 3 <;> by_cases y : i = 5 <;> by_cases z : i = 4 <;>
          simp [middle,contextResult,OpenTuring.Compiler.Source.prefixSummary,Store.set,OpenTuring.Equational.SearchProgram.fr,OpenTuring.Equational.SearchProgram.lv,OpenTuring.Equational.SearchProgram.goal,OpenTuring.Equational.SearchProgram.gues,OpenTuring.Equational.SearchProgram.markedIf,x,y,z] <;> rfl
      rw [eq] at swap
      apply Visits.next (k := .rows) _ (.refl _ _)
      apply Runs.pos (show s (reg goal) ≠ 0 by change s OpenTuring.Equational.SearchProgram.goal ≠ 0; omega)
      rw [decr]
      exact .zero stop (.cons (replayRules.exchange swap).2 (.consExit (by decide) (.go _ _)))
  | succ n ih =>
    let one := debit s goal
    let two := s.set OpenTuring.Equational.SearchProgram.goal (2*n+rev.toNat)
    let after := OpenTuring.Equational.SearchProgram.contextTokenEffect two
    have next : one OpenTuring.Equational.SearchProgram.goal = s OpenTuring.Equational.SearchProgram.goal-1 := Store.get_set _ _ _
    have value : debit one goal = two := by
      change (s.set OpenTuring.Equational.SearchProgram.goal (s OpenTuring.Equational.SearchProgram.goal-1)).set OpenTuring.Equational.SearchProgram.goal (one OpenTuring.Equational.SearchProgram.goal-1) = _
      simp only [two,next,Store.set_set]
      congr 1
      omega
    have clean₂ : Scratch two := ⟨
      by simpa [two,Store.set,OpenTuring.Equational.SearchProgram.goal,OpenTuring.Equational.SearchProgram.expected] using clean.expectedEmpty,
      by simpa [two,Store.set,OpenTuring.Equational.SearchProgram.goal,OpenTuring.Equational.SearchProgram.tok] using clean.tokenEmpty,
      by simpa [two,Store.set,OpenTuring.Equational.SearchProgram.goal,OpenTuring.Equational.SearchProgram.u] using clean.auxiliaryEmpty⟩
    have token := OpenTuring.Equational.SearchProgram.run_contextToken two clean₂
    have fields := (seq_replay replayRules.field replayRules.field token).2
    have afterClean : Scratch after := by
      have expectedEmpty : s 10 = 0 := clean.expectedEmpty
      have tokenEmpty : s 9 = 0 := clean.tokenEmpty
      have auxiliaryEmpty : s 7 = 0 := clean.auxiliaryEmpty
      refine ⟨?_,?_,?_⟩ <;>
        simp [after,OpenTuring.Equational.SearchProgram.contextTokenEffect,two,Store.set,OpenTuring.Equational.SearchProgram.fr,OpenTuring.Equational.SearchProgram.lv,OpenTuring.Equational.SearchProgram.gues,OpenTuring.Equational.SearchProgram.goal,OpenTuring.Equational.SearchProgram.expected,OpenTuring.Equational.SearchProgram.tok,OpenTuring.Equational.SearchProgram.u,
          expectedEmpty,tokenEmpty,auxiliaryEmpty]
    have code' : after OpenTuring.Equational.SearchProgram.goal = 2*n+rev.toNat := by
      simp [after,OpenTuring.Equational.SearchProgram.contextTokenEffect,two,Store.set,OpenTuring.Equational.SearchProgram.goal,OpenTuring.Equational.SearchProgram.fr,OpenTuring.Equational.SearchProgram.lv,OpenTuring.Equational.SearchProgram.gues]
    have finish := ih after afterClean code'
    have output : contextResult n rev after = contextResult (n+1) rev s := by
      funext i
      cases rev <;> by_cases a : i = 3 <;> by_cases b : i = 5 <;>
        by_cases c : i = 2 <;> by_cases d : i = 4 <;>
        simp [contextResult,OpenTuring.Compiler.Source.prefixSummary,after,OpenTuring.Equational.SearchProgram.contextTokenEffect,two,Store.set,a,b,c,d,
          OpenTuring.Equational.SearchProgram.fr,OpenTuring.Equational.SearchProgram.lv,OpenTuring.Equational.SearchProgram.goal,OpenTuring.Equational.SearchProgram.gues,OpenTuring.Equational.SearchProgram.markedIf_and, Bool.and_eq_true, beq_iff_eq, and_assoc] <;> rfl
    rw [output] at finish
    apply Visits.next (k := .context) _ finish
    apply Runs.pos (show s (reg goal) ≠ 0 by change s OpenTuring.Equational.SearchProgram.goal ≠ 0; omega)
    apply Runs.pos (show one (reg goal) ≠ 0 by change one OpenTuring.Equational.SearchProgram.goal ≠ 0; omega)
    rw [show debit (debit s goal) goal = two from value]
    exact append_normal fields (.consExit (by decide) (.go .context after) : Runs (.seq [.go .context]) _ _ _)

end I3_276.Search
