module
public import I3_276.Search.RowRun
open OpenTuring (Store)

@[expose] public section

open OpenTuring
namespace I3_276.Search.RowPaths
open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed
open OpenTuring.Calculus.RelationEquations.Guarded.Templates (Instruction)
open OpenTuring.Equational.SearchProgram (Scratch FrontBounds scanMatch markedIf wordEffect wordEffect_append markedIf_and)
open Enumeration (Choice)

theorem replay_filter (dict : Nat) (es : List Event) (s : (Store Nat (Fin 12))) :
    replay dict es s = (literals es).foldl (fun t i => effect dict i t) s := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp [replay,literals,List.filterMap, eventEffect] at ih ⊢ <;> first | exact ih _ | rfl

theorem side_effect (dict : Nat) (is : List Instruction) (s : (Store Nat (Fin 12))) (side : .reverse ∉ is) :
    is.foldl (fun t i => effect dict i t) s =
      wordEffect (is.flatMap (OpenTuring.Rewriting.PatternInstruction.substitute (PackedCaptures.fields dict))) s := by
  induction is generalizing s with
  | nil =>
    simp only [List.foldl_nil,List.flatMap_nil,wordEffect,scanMatch,markedIf,↓reduceIte]
    rw [Store.set_same,Store.set_same]
  | cons i is ih =>
    simp only [List.mem_cons,not_or] at side
    rw [List.foldl_cons,ih _ side.2,List.flatMap_cons,wordEffect_append]
    cases i <;> first | rfl | exact (side.1 rfl).elim

def output (c : Choice) (dict : Nat) (s : (Store Nat (Fin 12))) : (Store Nat (Fin 12)) :=
  let (x,y) := TokenTrial.words c.branch dict
  let a := wordEffect x s
  wordEffect y ((a.set (reg fr) (a (reg lv))).set (reg lv) (a (reg fr)))

theorem replay_choice (c : Choice) (dict : Nat) (s : (Store Nat (Fin 12))) :
    replay dict (events c) s = output c dict s := by
  rw [replay_filter,emits_row,List.foldl_append,List.foldl_append]
  rw [side_effect _ _ _ (Enumeration.one_exchange c).1, side_effect _ _ _ (Enumeration.one_exchange c).2]
  unfold output
  rw [← Enumeration.source_side_tokens]
  rfl

/-- Execution of the complete source trie for every well-formed scratch
configuration, including mismatches and oversized selectors. -/
theorem run_rows (s : (Store Nat (Fin 12))) (clean : Scratch s) (counter : s (reg goal) = 0) :
    let w := s (reg dc)
    let (c,tail) := Enumeration.choose w (s (reg pl))
    let (x,y) := TokenTrial.words c.branch w
    let first := scanMatch x (s (reg fr))
    let second := scanMatch y (s (reg lv))
    ∃ t, Runs (trie depth words) s .normal t ∧ Scratch t ∧
      t (reg pl) = tail ∧ t (reg fr) = second.rest ∧ t (reg lv) = first.rest ∧
      t (reg guess) = markedIf (s (reg guess)) (first.valid = true ∧ second.valid = true) ∧
      t (reg dc) = w ∧ t (reg np) = s (reg np) ∧ t 11 = s 11 := by
  let w := s (reg dc)
  let stream := s (reg pl)
  let init := s (reg tmp)
  let c := (Enumeration.choose w stream).1
  let tail := (Enumeration.choose w stream).2
  have picked := selected_gates w stream init
  change (∀ z ∈ gates c, Gate.holds w stream init z) ∧ suffix (levels c) stream = tail at picked
  have al : Align w stream init start s := ⟨rfl,rfl,counter,rfl⟩
  obtain ⟨cert,guards,levels'⟩ := certificate c
  obtain ⟨t,steps,aligned,ct,obs⟩ := realize (es := events c)
    (gs := (checked c).1) (b := (checked c).2) al clean cert (guards ▸ picked.1)
  rw [replay_choice] at obs
  have queue : t (reg pl) = tail := by
    calc
      t (reg pl) = suffix (checked c).2.level stream := aligned.queue
      _ = suffix (levels c) stream := congrArg (fun level => suffix level stream) levels'
      _ = tail := picked.2
  refine ⟨t,tree_source ▸ tree_runs (walks c) steps,ct,queue,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | exact (obs.frame 11 ((unassigned_iff 11).mpr rfl)).trans (by simp [output,wordEffect,Store.set,reg,fr,lv,OpenTuring.Equational.SearchProgram.fr,OpenTuring.Equational.SearchProgram.gues])
    | exact obs.word.trans (by simp [output,wordEffect,Store.set,reg,fr,lv,OpenTuring.Equational.SearchProgram.fr,OpenTuring.Equational.SearchProgram.gues,OpenTuring.Equational.SearchProgram.np])
    | exact obs.dictionary.trans (by simp [output,wordEffect,Store.set,reg,fr,lv,OpenTuring.Equational.SearchProgram.fr,OpenTuring.Equational.SearchProgram.gues,OpenTuring.Equational.SearchProgram.dc,w,dc])
    | exact obs.left.trans (by change output c w s 3 = (scanMatch (TokenTrial.words c.branch w).2 (s 5)).rest; simp [output,wordEffect,Store.set,reg,fr,lv,OpenTuring.Equational.SearchProgram.fr,OpenTuring.Equational.SearchProgram.gues])
    | exact obs.right.trans (by change output c w s 5 = (scanMatch (TokenTrial.words c.branch w).1 (s 3)).rest; simp [output,wordEffect,Store.set,reg,fr,lv,OpenTuring.Equational.SearchProgram.fr,OpenTuring.Equational.SearchProgram.gues])
    | exact obs.marker.trans (by change output c w s 4 = markedIf (s 4) ((scanMatch (TokenTrial.words c.branch w).1 (s 3)).valid = true ∧ (scanMatch (TokenTrial.words c.branch w).2 (s 5)).valid = true); simp [output,wordEffect,Store.set,reg,fr,lv,OpenTuring.Equational.SearchProgram.fr,OpenTuring.Equational.SearchProgram.gues]; exact markedIf_and _ _ _)

end I3_276.Search.RowPaths
