module
public import I3_276.Search.PrimitiveReplay
public import I3_276.Proof.PackedCalculus
open OpenTuring (Store)

@[expose] public section

open OpenTuring

namespace I3_276.Search

open OpenTuring.Calculus.RelationEquations
open OpenTuring.Equational.SearchProgram (Scratch scanLoopEffect run_dictionaryPart run_copy)

def prepared (slot : Fin 4) (s : (Store Nat (Fin 12))) : (Store Nat (Fin 12)) :=
  if slot = 2 then s else
    (s.set (reg goal) 0).set (reg tmp) ((PackedCaptures.coordinates (s (reg dc))).coordinate slot)

def postEffect (slot : Fin 4) (s : (Store Nat (Fin 12))) : (Store Nat (Fin 12)) :=
  scanLoopEffect slot (s.set (reg goal) (s (reg goal)+1))

theorem run_capture (slot : Fin 4) (s : (Store Nat (Fin 12))) (clean : Scratch s) :
    Runs (capture slot) s .normal (postEffect slot (prepared slot s)) := by
  let zeroGoal := s.set (reg goal) 0
  let zeroTmp := zeroGoal.set (reg tmp) 0
  let loaded := zeroGoal.set (reg tmp) (s (reg dc))
  let selected (n : Nat) := zeroGoal.set (reg tmp) n
  have first := (clear_replay goal (OpenTuring.Compiler.Source.run_clear _ s)).2
  have second := (clear_replay tmp (OpenTuring.Compiler.Source.run_clear _ zeroGoal)).2
  have copyRun := run_copy (a := reg dc) (b := reg tmp) (by decide) (by decide) (by decide) zeroTmp
    (by simpa [zeroTmp,zeroGoal,Store.set,reg,dc,tmp,goal,OpenTuring.Equational.SearchProgram.u] using clean.auxiliaryEmpty)
  have third : Runs (copy dc tmp) zeroTmp .normal loaded := by
    have h := (replayRules.copy dc tmp copyRun).2
    simpa [zeroTmp,zeroGoal,loaded,Store.set_set,Store.get_set_other,reg,goal,dc,tmp] using h
  have good (n : Nat) : Scratch (selected n) := ⟨
    by simpa [selected,zeroGoal,Store.set,reg,goal,tmp,OpenTuring.Equational.SearchProgram.expected] using clean.expectedEmpty,
    by simpa [selected,zeroGoal,Store.set,reg,goal,tmp,OpenTuring.Equational.SearchProgram.tok] using clean.tokenEmpty,
    by simpa [selected,zeroGoal,Store.set,reg,goal,tmp,OpenTuring.Equational.SearchProgram.u] using clean.auxiliaryEmpty⟩
  have part (b : Bool) (n : Nat) : Runs (dictionaryPart b) (selected n) .normal
      (selected (if b then (OpenTuring.Encoding.Pairing.Cantor.unpair n).1 else (OpenTuring.Encoding.Pairing.Cantor.unpair n).2)) := by
    have h := (replayRules.dictionaryPart b (run_dictionaryPart b (selected n)
      (good n).expectedEmpty (good n).auxiliaryEmpty)).2
    simpa [selected,reg,tmp,OpenTuring.Equational.SearchProgram.tmp,Store.set_set] using h
  have split : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by omega
  rcases split with rfl | rfl | rfl | rfl
  · exact .cons first (.cons second (.cons third (.cons (part false _) (.cons (run_post_scan 0 _ (good _)) (.nil _)))))
  · exact .cons first (.cons second (.cons third (.cons (part true _)
      (.cons (part false _) (.cons (run_post_scan 1 _ (good _)) (.nil _))))))
  · exact run_post_scan _ s clean
  · exact .cons first (.cons second (.cons third (.cons (run_post_scan 3 _ (good _)) (.nil _))))

open OpenTuring.Equational (scanRaw)
open OpenTuring.Equational.SearchProgram (scanMatch markedIf bias)
open OpenTuring.Calculus.RelationEquations.Guarded.Templates (Instruction)

/-- The two extra live values needed when the source reaches slot c.
Other slots begin by clearing their goal and restoring their dictionary. -/
def ReadyFor (slot : Fin 4) (s : (Store Nat (Fin 12))) : Prop :=
  slot = 2 → s (reg goal) = 0 ∧ s (reg tmp) = (PackedCaptures.coordinates (s (reg dc))).c

def captureEffect (slot : Fin 4) (s : (Store Nat (Fin 12))) : (Store Nat (Fin 12)) :=
  let d := PackedCaptures.coordinates (s (reg dc))
  let m := scanMatch (d.capture slot).tokens (s (reg fr))
  (((s.set (reg goal) 0).set (reg tmp) (scanRaw (bias slot) (d.coordinate slot) 1).2).set
    (reg fr) m.rest).set (reg guess) (markedIf (s (reg guess)) (m.valid = true))

theorem capture_effect (slot : Fin 4) (s : (Store Nat (Fin 12))) (ready : ReadyFor slot s) :
    postEffect slot (prepared slot s) = captureEffect slot s := by
  let d := PackedCaptures.coordinates (s (reg dc))
  let p := prepared slot s
  have gt : p (reg goal) = 0 := by
    by_cases hc : slot = 2
    · simpa [p,prepared,hc] using (ready hc).1
    · simp [p,prepared,hc,Store.set,reg,goal,tmp]
  have dt : p (reg tmp) = d.coordinate slot := by
    by_cases hc : slot = 2
    · subst slot
      exact (ready rfl).2
    · simp [p,prepared,hc,d]
  have frEq : p (reg fr) = s (reg fr) := by
    by_cases hc : slot = 2 <;> simp [p,prepared,hc,Store.set,reg,fr,goal,tmp]
  have guEq : p (reg guess) = s (reg guess) := by
    by_cases hc : slot = 2 <;> simp [p,prepared,hc,Store.set,reg,guess,goal,tmp]
  have tokens := d.capture_tokens slot
  rw [← OpenTuring.Equational.SearchProgram.bias_eq_offset] at tokens
  let started := p.set (reg goal) 1
  have pg : started OpenTuring.Equational.SearchProgram.goal = 1 := Store.get_set _ _ _
  have pt : started OpenTuring.Equational.SearchProgram.tmp = d.coordinate slot := by
    simpa [started,Store.set,reg,goal,tmp,OpenTuring.Equational.SearchProgram.tmp] using dt
  have pf : started OpenTuring.Equational.SearchProgram.fr = s (reg fr) := by
    simpa [started,Store.set,reg,goal,fr,OpenTuring.Equational.SearchProgram.fr] using frEq
  have pm : started OpenTuring.Equational.SearchProgram.gues = s (reg guess) := by
    simpa [started,Store.set,reg,goal,guess,OpenTuring.Equational.SearchProgram.gues] using guEq
  change scanLoopEffect slot (p.set (reg goal) (p (reg goal)+1)) = _
  rw [gt]
  change scanLoopEffect slot started = _
  simp only [scanLoopEffect,captureEffect,pg,pt,pf,pm,show PackedCaptures.coordinates (s (reg dc)) = d from rfl,tokens]
  funext i
  by_cases hc : slot = 2 <;> by_cases a : i = reg goal <;> by_cases b : i = reg tmp <;>
    simp_all [started,p,prepared,Store.set,reg,goal,tmp,fr,guess,OpenTuring.Equational.SearchProgram.tmp,
      OpenTuring.Equational.SearchProgram.goal,OpenTuring.Equational.SearchProgram.fr,OpenTuring.Equational.SearchProgram.gues]

theorem run_capture_fields (slot : Fin 4) (s : (Store Nat (Fin 12))) (h : Scratch s) (r : ReadyFor slot s) :
    Runs (capture slot) s .normal (captureEffect slot s) :=
  (capture_effect slot s r) ▸ run_capture slot s h

end I3_276.Search
