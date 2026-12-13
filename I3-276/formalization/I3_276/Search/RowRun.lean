module
public import I3_276.Search.RowControl
open OpenTuring (Store)

@[expose] public section

open OpenTuring
namespace I3_276.Search.RowPaths
open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed
open OpenTuring.Calculus.RelationEquations.Guarded.Templates (Instruction)
open OpenTuring.Equational.SearchProgram (Scratch FrontBounds bias scanMatch markedIf wordEffect run_read run_exchange run_literalToken)

def effect (dict : Nat) (i : Instruction) (s : (Store Nat (Fin 12))) : (Store Nat (Fin 12)) :=
  match i with
  | .reverse => (s.set (reg fr) (s (reg lv))).set (reg lv) (s (reg fr))
  | i => wordEffect (OpenTuring.Rewriting.PatternInstruction.substitute (PackedCaptures.fields dict) i) s

def eventEffect (dict : Nat) (e : Event) (s : (Store Nat (Fin 12))) : (Store Nat (Fin 12)) :=
  match e with
  | .emit i => effect dict i s
  | _ => s

structure Align (dict stream initial : Nat) (a : Registers) (s : (Store Nat (Fin 12))) : Prop where
  dictionary : s (reg dc) = dict
  queue : s (reg pl) = suffix a.level stream
  pending : s (reg goal) = a.g.eval dict stream initial
  scratch : s (reg tmp) = a.t.eval dict stream initial

local macro "simpleregs" : tactic => `(tactic|
  simp_all [Store.set,reg,np,pl,goal,fr,guess,lv,dc,u,tmp,tok,expct,OpenTuring.Equational.SearchProgram.np,
    OpenTuring.Equational.SearchProgram.pl,OpenTuring.Equational.SearchProgram.goal,OpenTuring.Equational.SearchProgram.fr,
    OpenTuring.Equational.SearchProgram.gues,OpenTuring.Equational.SearchProgram.lv,OpenTuring.Equational.SearchProgram.dc,
    OpenTuring.Equational.SearchProgram.u,OpenTuring.Equational.SearchProgram.tmp,OpenTuring.Equational.SearchProgram.tok,
    OpenTuring.Equational.SearchProgram.expected])

private theorem updated {dict stream init a s e pre b}
    (aligned : Align dict stream init a s) (clean : Scratch s) (checked : update e a = some (pre,b))
    (gates : ∀ z ∈ pre, Gate.holds dict stream init z) :
    ∃ t, Step e s t ∧ Align dict stream init b t ∧ Scratch t ∧ FrontBounds (eventEffect dict e s) t := by
  obtain ⟨hd,hp,hg,ht⟩ := aligned
  have he := clean.expectedEmpty
  have hu := clean.auxiliaryEmpty
  have hk := clean.tokenEmpty
  cases e with
  | read =>
    by_cases h0 : a.g = .zero
    · simp [update,h0] at checked
      obtain ⟨rfl,rfl⟩ := checked
      have run := (replayRules.read goal (run_read (target := reg goal) (by decide) (by decide) s hk hu)).2
      refine ⟨_,.read run,?_,?_,?_⟩
      all_goals constructor <;> (try simp only [Value.eval,suffix,eventEffect] at *) <;> (try simpleregs) <;> rfl
    · simp [update,h0] at checked
  | test suf d =>
    cases suf <;> cases d <;> simp only [update,↓reduceIte,Bool.false_eq_true] at checked <;>
      obtain ⟨rfl,rfl⟩ := checked
    · have z := gates _ List.mem_cons_self
      change Value.eval _ _ _ _ = 0 at z
      exact ⟨s,.zero (hg.trans z),⟨hd,hp,hg.trans z,ht⟩,clean,.refl _⟩
    · have z := gates _ List.mem_cons_self
      change Value.eval _ _ _ _ ≠ 0 at z
      refine ⟨_,.pos (hg ▸ z),?_,?_,?_⟩
      all_goals constructor <;> (try simp only [debit,Value.eval,eventEffect] at *) <;> (try simpleregs) <;> rfl
    · have z := gates _ List.mem_cons_self
      change Value.eval _ _ _ _ = 0 at z
      exact ⟨s,.zero (ht.trans z),⟨hd,hp,hg,ht.trans z⟩,clean,.refl _⟩
    · have z := gates _ List.mem_cons_self
      change Value.eval _ _ _ _ ≠ 0 at z
      refine ⟨_,.pos (ht ▸ z),?_,?_,?_⟩
      all_goals constructor <;> (try simp only [debit,Value.eval,eventEffect] at *) <;> (try simpleregs) <;> rfl
  | emit i =>
    cases i with
    | literal token =>
      simp [update] at checked
      obtain ⟨rfl,rfl⟩ := checked
      have run := (replayRules.literal token (run_literalToken token s clean)).2
      refine ⟨_,.emit run,?_,?_,?_⟩
      all_goals constructor <;> (try simp only [OpenTuring.Equational.SearchProgram.literalEffect,wordEffect,
        eventEffect,effect,OpenTuring.Rewriting.PatternInstruction.substitute]) <;> (try simpleregs) <;> rfl
    | reverse =>
      simp [update] at checked
      obtain ⟨rfl,rfl⟩ := checked
      have run := (replayRules.exchange (run_exchange s hu)).2
      refine ⟨_,.emit run,?_,?_,?_⟩
      all_goals constructor <;> (try simp only [eventEffect,effect]) <;> (try simpleregs) <;> rfl
    | capture i =>
      by_cases bad : i = 2 ∧ (a.t ≠ .after 1 ∨ a.g ≠ .zero)
      · simp [update,bad] at checked
      simp [update,bad] at checked
      obtain ⟨rfl,rfl⟩ := checked
      have ready : ReadyFor i s := by
        intro hi
        have good : a.t = .after 1 ∧ a.g = .zero := by
          constructor
          · exact Classical.byContradiction fun h => bad ⟨hi,Or.inl h⟩
          · exact Classical.byContradiction fun h => bad ⟨hi,Or.inr h⟩
        rw [good.1] at ht
        rw [good.2] at hg
        exact ⟨hg,hd ▸ ht⟩
      have run := run_capture_fields i s clean ready
      refine ⟨_,.emit run,?_,?_,?_⟩
      all_goals constructor <;> (try simp only [captureEffect,eventEffect,effect,wordEffect,
        Value.eval,OpenTuring.Rewriting.PatternInstruction.substitute,PackedCaptures.fields]) <;> (try simpleregs) <;> rfl

theorem respects (dict : Nat) (e : Event) {s t : (Store Nat (Fin 12))} (h : FrontBounds s t) :
    FrontBounds (eventEffect dict e s) (eventEffect dict e t) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  cases e with
  | test | read => exact ⟨h1,h2,h3,h4,h5,h6⟩
  | emit i => cases i <;> constructor <;> (try simp only [eventEffect,effect,wordEffect]) <;> (try simpleregs) <;> rfl

def replay (dict : Nat) (es : List Event) (s : (Store Nat (Fin 12))) : (Store Nat (Fin 12)) :=
  es.foldl (fun t e => eventEffect dict e t) s

theorem realize {dict stream init a s es gs b}
    (al : Align dict stream init a s) (clean : Scratch s) (checked : check es a = some (gs,b))
    (valid : ∀ z ∈ gs, Gate.holds dict stream init z) :
    ∃ t, Steps es s t ∧ Align dict stream init b t ∧ Scratch t ∧ FrontBounds (replay dict es s) t := by
  induction es generalizing a s gs with
  | nil =>
    simp [check] at checked
    obtain ⟨rfl,rfl⟩ := checked
    exact ⟨_,.nil,al,clean,.refl _⟩
  | cons e es ih =>
    cases h : update e a with
    | none => simp [check,h] at checked
    | some step =>
      obtain ⟨pre,c⟩ := step
      cases k : check es c with
      | none => simp [check,h,k] at checked
      | some run =>
        obtain ⟨post,d⟩ := run
        simp [check,h,k] at checked
        obtain ⟨rfl,rfl⟩ := checked
        obtain ⟨m,first,alc,sc,obs⟩ := updated al clean h (fun z hz => valid z (List.mem_append_left _ hz))
        obtain ⟨t,tail,alt,st,obs'⟩ := ih alc sc k (fun z hz => valid z (List.mem_append_right _ hz))
        have lift (xs : List Event) {x y : (Store Nat (Fin 12))} (b : FrontBounds x y) :
            FrontBounds (replay dict xs x) (replay dict xs y) := by
          induction xs generalizing x y with
          | nil => exact b
          | cons i _ ih => exact ih (respects dict i b)
        exact ⟨t,.cons first tail,alt,st,(lift es obs).trans obs'⟩

end I3_276.Search.RowPaths
