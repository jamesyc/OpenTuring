module
public import I3_276.Search.OuterOutput
open OpenTuring (Store)

@[expose] public section

open OpenTuring
open OpenTuring.Rewriting.Encoded
open OpenTuring.Encoding.Words OpenTuring.Encoding.Words.Cantor

namespace I3_276.SchedulerProof
open OpenTuring.Equational OpenTuring.Equational.SearchProgram
open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed OpenTuring.Compiler
open I3_276.TokenTrial (accepted orient)

def scanFronts (xs ys : List Token) (f b : Nat) : Bool :=
  let a := scanMatch xs f
  let z := scanMatch ys b
  a.valid && z.valid && (z.rest == a.rest)

theorem scanned_match (xs ys : List Token) (f b : Nat) :
    scanFronts xs ys f b =
      (match matchTokens xs f, matchTokens ys b with
      | some a,some z => a == z | _,_ => false) := by
  rw [scanMatch_exact,scanMatch_exact]
  unfold scanFronts
  cases e : (scanMatch xs f).valid <;> cases k : (scanMatch ys b).valid <;> simp [e,k,BEq.comm]

theorem actual_trial_mark (s : Scheduler) (h : TrialHeader) (x y : List Token) :
    let t := TrieInput s h
    let a := scanMatch x (t fr)
    let b := scanMatch y (t lv)
    markedIf (markedIf (t gues) (a.valid = true ∧ b.valid = true)) (b.rest = a.rest) =
    let w := orient h.reverse (x,y)
    if accepted h.position s.incumbent h.proposal w.1 w.2 then h.proposal else 0 := by
  let view := h.prefix s.incumbent
  let t := TrieInput s h
  have hp := Source.prefixSummary_correct h.position s.incumbent h.proposal
  change compareRawPrefix _ _ _ = (if view.1 then some view.2 else none) at hp
  have seed : t gues = markedIf h.proposal (view.1 = true) := by simp [t,TrieInput,view,gues]
  have eq : (scanFronts x y (t fr) (t lv) = true) ↔
      ((scanMatch x (t fr)).valid = true ∧ (scanMatch y (t lv)).valid = true) ∧
      (scanMatch y (t lv)).rest = (scanMatch x (t fr)).rest := by
    simp [scanFronts]
  have comparison : let w := orient h.reverse (x,y)
      accepted h.position s.incumbent h.proposal w.1 w.2 = (view.1 && scanFronts x y (t fr) (t lv)) := by
    rw [scanned_match]
    unfold accepted acceptTokens
    rw [hp]
    cases good : view.1
    · simp
    · cases dir : h.reverse
      all_goals simp only [t,TrieInput,Store.set,show h.prefix s.incumbent = view from rfl,dir,orient,
        Bool.false_eq_true,↓reduceIte,fr,lv,dc,gues,pl,good,Bool.true_and]
      · cases m : matchTokens x view.2.1 <;> cases n : matchTokens y view.2.2 <;> simp [m,n]
      · cases m : matchTokens x view.2.2 <;> cases n : matchTokens y view.2.1 <;> simp [m,n,BEq.comm]
  change markedIf (markedIf (t gues) _) _ = _
  simp only [seed,comparison,Bool.and_eq_true,eq,markedIf,and_assoc,show TrieInput s h = t from rfl]
  split <;> split <;> simp_all [t]
end I3_276.SchedulerProof
