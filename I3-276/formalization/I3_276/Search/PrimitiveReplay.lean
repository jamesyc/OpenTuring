module
public import I3_276.Search.MacroRules
public import OpenTuring.Calculus.GuardedEquations.Search.SearchInstructions
open OpenTuring (Store)

@[expose] public section

open OpenTuring

open OpenTuring.Encoding.Words

namespace I3_276.Search

open OpenTuring.Compiler (Program Executes)

/-- Transport normal executions of a reference macro into the source AST.
All fragments handled here are free of nonlocal scheduler jumps. -/
def Replays (p : Stmt) (q : (Program (Fin 12))) : Prop :=
  ∀ {s t out}, Executes q s out t → out = .normal ∧ Runs p s .normal t

private theorem single {s t p} (h : Runs p s .normal t) : Runs (.seq [p]) s .normal t :=
  .cons h (.nil _)

theorem seq_replay {p q a b} (hp : Replays p a) (hq : Replays q b) :
    Replays (.seq [p,q]) (.seq a b) := by
  intro s t out h
  cases h with
  | leftExit h exit => rw [(hp h).1] at exit; contradiction
  | rightExit left right exit =>
    rw [(hq right).1] at exit
    cases exit
    exact ⟨rfl,.cons (hp left).2 (single (hq right).2)⟩
  | reenter first second _ => cases (hq second).1

theorem inc_replay (r : Nat) : Replays (.inc r) (OpenTuring.Compiler.Source.inc (reg r)) := by
  intro s t out h
  obtain ⟨rfl,rfl⟩ := h.deterministic (OpenTuring.Compiler.Source.run_inc _ _)
  exact ⟨rfl,.inc _ _⟩

theorem nil_replay : Replays (.seq []) (OpenTuring.Compiler.Source.break_ 0) := by
  intro s t out h
  cases h
  exact ⟨rfl,.nil _⟩

theorem ifZeroElseDecrement_replay {r : Nat} {p : Stmt} {q : (Program (Fin 12))} (hp : Replays p q) :
    Replays (.branch r (.seq []) p) (OpenTuring.Compiler.Source.ifZeroElseDecrement (reg r) q) := by
  intro s t out h
  by_cases z : s (reg r) = 0
  · have inner : Executes (.seq (OpenTuring.Compiler.Source.dec (reg r))
        (OpenTuring.Compiler.Source.break_ 1)) s .normal s :=
      .leftExit (OpenTuring.Compiler.Source.dec_zero z) rfl
    cases h with
    | leftExit first ex => rw [(first.deterministic inner).1] at ex; contradiction
    | rightExit first second ex =>
      obtain ⟨_,rfl⟩ := first.deterministic inner
      obtain ⟨rfl, hrun⟩ := hp second
      cases ex
      exact ⟨rfl,.zero z hrun⟩
    | reenter first second _ => cases (hp second).1
  · obtain ⟨rfl,rfl⟩ := h.deterministic (OpenTuring.Compiler.Source.ifZeroElseDecrement_pos z)
    exact ⟨rfl,.pos z (.nil _)⟩

private theorem decrementIfPositive_replay {r : Nat} {p : Stmt} {q : (Program (Fin 12))} (hp : Replays p q) :
    Replays (.branch r p (.seq [])) (OpenTuring.Compiler.Source.decrementIfPositive (reg r) q) := by
  intro s t out h
  by_cases z : s (reg r) = 0
  · obtain ⟨rfl,rfl⟩ := h.deterministic (OpenTuring.Compiler.Source.decrementIfPositive_zero z)
    exact ⟨rfl,.zero z (.nil _)⟩
  · have dec := OpenTuring.Compiler.Source.dec_pos z
    cases h with
    | leftExit first ex => rw [(first.deterministic dec).1] at ex; contradiction
    | rightExit first second ex =>
      obtain ⟨_,rfl⟩ := first.deterministic dec
      obtain ⟨rfl,hn⟩ := hp second
      cases ex
      exact ⟨rfl,.pos z hn⟩
    | reenter first second _ => cases (hp second).1

theorem loop_replay {r : Nat} {p : Stmt} {q : (Program (Fin 12))} (hp : Replays p q) :
    Replays (.loop r false p) (OpenTuring.Compiler.Source.whileDecrementing (reg r) q) := by
  intro s t out h
  generalize eq : OpenTuring.Compiler.Source.whileDecrementing (reg r) q = tree at h
  induction h with
  | instruction =>
    cases eq
  | @leftExit left s t right out flow first exit ih =>
    cases eq
    by_cases z : s (reg r) = 0
    · obtain ⟨rfl,rfl⟩ := first.deterministic (OpenTuring.Compiler.Source.dec_zero z)
      cases exit
      exact ⟨rfl,.loopZero _ z⟩
    · rw [(first.deterministic (OpenTuring.Compiler.Source.dec_pos z)).1] at exit
      contradiction
  | rightExit first second exit _ _ =>
    cases eq
    cases second with
    | leftExit body inner => rw [(hp body).1] at inner; contradiction
    | rightExit body cont inner =>
      have hc := cont.deterministic (OpenTuring.Compiler.Source.run_continue 1 _)
      rw [hc.1] at inner
      cases inner
      contradiction
    | reenter body cont _ => cases (cont.deterministic (OpenTuring.Compiler.Source.run_continue 1 _)).1
  | @reenter a s mid b t out u first second again _ _ ih =>
    cases eq
    by_cases z : s (reg r) = 0
    · cases (first.deterministic (OpenTuring.Compiler.Source.dec_zero z)).1
    · obtain ⟨_,rfl⟩ := first.deterministic (OpenTuring.Compiler.Source.dec_pos z)
      obtain ⟨finish,tail⟩ := ih rfl
      refine ⟨finish,.loopPos z ?_ tail⟩
      cases second with
      | leftExit body inner => rw [(hp body).1] at inner; contradiction
      | rightExit body cont inner =>
        obtain ⟨_,rfl⟩ := cont.deterministic (OpenTuring.Compiler.Source.run_continue 1 _)
        exact (hp body).2
      | reenter body cont _ => cases (cont.deterministic (OpenTuring.Compiler.Source.run_continue 1 _)).1


open OpenTuring.Compiler


theorem single_replay {p q} (h : Replays p q) : Replays (.seq [p]) q :=
  fun run => ⟨(h run).1, single (h run).2⟩

theorem cons_replay {p ps a b} (hp : Replays p a) (ht : Replays (.seq ps) b) :
    Replays (.seq (p::ps)) (.seq a b) := by
  intro s t out h
  cases h with
  | leftExit h exit => rw [(hp h).1] at exit; contradiction
  | rightExit left right exit =>
    rw [(ht right).1] at exit
    cases exit
    exact ⟨rfl,.cons (hp left).2 (ht right).2⟩
  | reenter first second _ => cases (ht second).1

theorem clear_replay (r : Nat) : Replays (clear r) (Source.clear (reg r)) := by
  intro s t out h
  obtain ⟨rfl,rfl⟩ := h.deterministic (Source.run_clear _ _)
  refine ⟨rfl,?_⟩
  clear h
  generalize hn : s (reg r) = n
  induction n generalizing s with
  | zero =>
    rw [← hn,Store.set_same]
    exact .loopZero _ hn
  | succ n ih =>
    have next := ih (s := debit s r) (by simp [debit,hn])
    simp only [debit,Store.set_set] at next
    exact .loopPos (by omega) (.nil _) next

theorem replayRules : MacroRules Replays where
  inc := inc_replay
  clear := clear_replay
  single := single_replay
  cons := cons_replay
  empty := nil_replay
  loop := loop_replay
  ifZeroElseDecrement := ifZeroElseDecrement_replay
  decrementIfPositive := decrementIfPositive_replay

open OpenTuring.Equational.SearchProgram (Scratch scanLoopEffect scanBodyEffect run_scanBody run_scanLoop scanBody_clean)

theorem run_post_scan (slot : Fin 4) (s : (Store Nat (Fin 12))) (clean : Scratch s) :
    Runs (.loop goal true (scanBody slot)) s .normal
      (scanLoopEffect slot (s.set (reg goal) (s (reg goal) + 1))) := by
  let raised := s.set (reg goal) (s (reg goal) + 1)
  let middle := scanBodyEffect slot s
  have body := run_scanBody slot s clean
  have tail := run_scanLoop slot middle (scanBody_clean slot s clean)
  have forward := (loop_replay (r := goal) (replayRules.scanBody slot) tail).2
  have clean' : Scratch raised := ⟨
    by simpa [raised,Store.set,reg,goal,OpenTuring.Equational.SearchProgram.expected] using clean.expectedEmpty,
    by simpa [raised,Store.set,reg,goal,OpenTuring.Equational.SearchProgram.tok] using clean.tokenEmpty,
    by simpa [raised,Store.set,reg,goal,OpenTuring.Equational.SearchProgram.u] using clean.auxiliaryEmpty⟩
  have full := run_scanLoop slot raised clean'
  have pos : raised (reg goal) ≠ 0 := by simp [raised]
  have cancel : raised.set (reg goal) (raised (reg goal) - 1) = s := by
    simp [raised,Store.set_set,Store.set_same]
  have body' : Executes (OpenTuring.Equational.SearchProgram.scanBody slot)
      (raised.set (reg goal) (raised (reg goal) - 1)) .normal middle := by rwa [cancel]
  have fromRaised := Source.whileDecrementing_pos pos body' tail
  have finish := (fromRaised.deterministic full).2
  exact finish ▸ Runs.post ((replayRules.scanBody slot body).2) forward

end I3_276.Search
