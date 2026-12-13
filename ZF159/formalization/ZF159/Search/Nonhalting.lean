module
public import ZF159.Search.Dispatch
public import ZF159.Machine.Simulation
public import OpenTuring.Calculus.GuardedHull.Standard
public import OpenTuring.Calculus.GuardedHull.Semantics.Hull
public import OpenTuring.RegisterMachine.Blocks.Native

@[expose] public section
namespace ZF159
open OpenTuring OpenTuring.RegisterMachine OpenTuring.RegisterMachine.Blocks.Eight
open OpenTuring.Calculus.GuardedHull
open OpenTuring.Calculus.GuardedHull.Native (Interpretation Valid ordinary)
open OpenTuring.Internal

private abbrev execution := Native.execution program
private abbrev StateAt (i : Nat) (f : Frame Nat) := Native.state (N := 2283) i f.bank

/-- The last stack entry is a counter; every entry above it is a valid formula. -/
inductive Stack (I : Interpretation) : Nat → Prop
  | bottom {e : Nat} (he : 2 ≤ e) : Stack I (cantor e 0)
  | push {w a : Nat} : Valid I a → Stack I w → Stack I (cantor a w)

def Safe (I : Interpretation) (f : Frame Nat) : Prop :=
  (f.stack = 0 ∧ 2 ≤ f.hypothesis) ∨ (Stack I f.stack ∧ Valid I f.top ∧ Valid I f.hypothesis)

variable {I : Interpretation}

private theorem Stack.nonzero {w : Nat} (sw : Stack I w) : w ≠ 0 := by
  induction sw with
  | @bottom e lower =>
    rw [cantor_nat]
    have := OpenTuring.Encoding.Pairing.Cantor.left_le e 0
    omega
  | @push w a val rest ih =>
    rw [cantor_nat]
    exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero ih)
      (OpenTuring.Encoding.Pairing.Cantor.right_le a w))

private theorem pop_safe {w : Nat} (sw : Stack I w) (t p d : Nat) (ok : Valid I t) :
    Safe I ⟨cantorRight w, t, p, d, cantorLeft w⟩ := by
  cases sw with
  | bottom he => exact .inl ⟨by rw [cantorRight_pair], by simpa only [cantorLeft_pair] using he⟩
  | push val sw =>
    exact .inr (by simpa only [cantorRight_pair, cantorLeft_pair] using And.intro sw (And.intro ok val))

private theorem axiom_safe (f : Frame Nat) (a : Nat)
    (old : Stack I (cantor f.top f.stack)) (vh : Valid I f.hypothesis) :
    Safe I (f.axiomNext a) := by
  obtain ⟨w,t,p,d,h⟩ := f
  unfold Frame.axiomNext
  dsimp only
  let b := d + cantorLeft p
  let c := h + cantorLeft (cantorRight p)
  have gen : Valid I (cQ d h) := by
    rw [native_cQ]
    exact vh.gen d
  have hilbert : Valid I (cAxA7 a b c d) := by
    rw [native_cAxA7]
    exact .a7 a b c d
  have dist : Valid I (distribution a b c) := by
    rw [native_distribution]
    exact .distribution a b c
  have sw := Stack.push hilbert (Stack.push gen old)
  split
  · exact .inr ⟨sw, .zero, dist⟩
  · rename_i ne
    have bundle : Valid I (bundled a b c) := by
      rw [native_bundled]
      exact .bundled (fun eq => ne (.inr eq.symm)) (fun eq => ne (.inl eq.symm))
    exact .inr ⟨.push bundle (.push dist sw), .zero, .zero⟩

private theorem detach_safe (f : Frame Nat) (sw : Stack I f.stack)
    (vt : Valid I f.top) (vh : Valid I f.hypothesis) : Safe I f.detachNext := by
  unfold Frame.detachNext
  dsimp only
  split
  · rename_i hit
    have h := hit ▸ vh
    rw [native_cI] at h
    exact .inr ⟨.push .zero sw, .zero, h.mp vt⟩
  · exact pop_safe sw _ _ _ .zero

private theorem read_safe (f : Frame Nat) (tag : Nat)
    (sw : Stack I f.stack) (vt : Valid I f.top) (vh : Valid I f.hypothesis) :
    ∃ out, Native.Walk program 35 (clean f.stack f.top f.cursor tag f.depth f.hypothesis)
      18 out.bank ∧ Safe I out := by
  rcases tag with _ | _ | a
  · have miss : f.top + f.hypothesis ≠ 1 := by
      have := vt.ne_one
      have := vh.ne_one
      omega
    exact ⟨_, f.shift_run execution miss, pop_safe sw _ _ _ vh⟩
  · exact ⟨_, f.detach_run execution, detach_safe f sw vt vh⟩
  · exact ⟨_, f.axiom_run execution a, axiom_safe f a (sw.push vt) vh⟩

private theorem native_header (f : Frame Nat) (safe : Safe I f) :
    ∃ out n, 0 < n ∧ PartialRun.advance (step program) (StateAt 18 f) n = some (StateAt 18 out)
      ∧ Safe I out := by
  rcases safe with ⟨empty, lower⟩ | ⟨sw,vt,vh⟩
  · obtain ⟨w,t,p,d,h⟩ := f
    dsimp only at empty lower
    subst w
    have first : decAt program 18 0 21 19 := by decide +kernel
    let a := h + cantorLeft (p+h) - 2
    let mid : Frame Nat := ⟨0,h+1,cantorRight (p+h),d,0⟩
    have tag : h + cantorLeft (p+h) = a+1+1 := by dsimp [a]; omega
    have after := exposure_tag execution t p d h
    rw [tag] at after
    have next := mid.axiom_run execution a
    have ok := axiom_safe (I := I) mid a (Stack.bottom (by show 2 ≤ h+1; omega)) .zero
    have start : PartialRun.advance (step program) (Native.state (N := 2283) 18 (clean 0 t p 0 d h))
        1 = some (Native.state (N := 2283) 19 (clean 0 t p 0 d h)) := by
      simp only [PartialRun.advance, step, Native.state, first.2.2.2]
      rfl
    obtain ⟨n, run⟩ := after.trans next
    exact ⟨_, 1+n, by omega, PartialRun.advance_join start run, ok⟩
  · obtain ⟨m, head⟩ := ordinary_tag execution f.stack f.top f.cursor f.depth f.hypothesis sw.nonzero
    have pos : 0 < m := by
      by_contra! z
      have : m = 0 := by omega
      subst m
      have pc := congrArg (Option.map State.pc) head
      exact (by decide : (some (index 18 : PC)) ≠ some (index 35 : PC)) pc
    let mid : Frame Nat := {f with cursor := cantorRight f.cursor}
    obtain ⟨out, ⟨n, tail⟩, ok⟩ := read_safe mid (cantorLeft f.cursor) sw vt vh
    exact ⟨out, m+n, by omega, PartialRun.advance_join head tail, ok⟩

theorem register_nonhalting : ¬ PartialRun.Halts (step program) initial := by
  intro halted
  obtain ⟨n, finish, trail, stop⟩ := halted
  have impossible (m : Nat) : ∀ f, Safe ordinary f →
      PartialRun.advance (step program) (StateAt 18 f) m = some finish → False := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro f ok trail
      obtain ⟨out, k, pos, next, safe⟩ := native_header f ok
      obtain ⟨bound, rest⟩ := PartialRun.remaining_of_halted_run next trail stop
      exact ih (m-k) (by omega) out safe rest
  have boot : initial = StateAt 18 ⟨0,0,0,0,2⟩ := by
    unfold initial StateAt Native.state
    congr 1
    funext r
    revert r
    simp only [Reg, Fin.forall_fin_succ, Fin.forall_fin_zero]
    repeat' constructor
  rw [boot] at trail
  exact impossible n _ (.inl ⟨rfl, by decide⟩) trail

theorem nonhalting : ¬ machine.Halts := fun h => register_nonhalting (halts_iff_register.mp h)

end ZF159
