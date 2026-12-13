module
public import ZF155.Search.Trial
public import ZF155.Machine.Simulation

@[expose] public section
open OpenTuring.Calculus.GuardedHull.Native
namespace ZF155
open OpenTuring OpenTuring.RegisterMachine OpenTuring.Encoding.Pairing.Cantor

variable {I : Interpretation}

/-- If the stack is empty, the hypothesis register holds the trial number.
The next number is saved under the formulas of the mandatory first AX.
Neither the residual input nor the depth needs to be zero at the boundary. -/
theorem restart (t p a d h : Nat) (counter : 2 ≤ h) :
    Returns I (h+1) (fun n q => 2 ≤ n ∧ q = dropFour (p+h)) 26 (clean 0 t p a d h) := by
  have clear (x : Nat) : Walk 26 (clean 0 x p a d h) 27 (clean 0 0 p a d h) := by
    have test : decAt 26 2 26 27 := by decide +kernel
    induction x with
    | zero => exact Walk.zero test _ rfl
    | succ x ih => exact (Walk.dec test _ x rfl).trans ih
  have fill (x y f : Nat) : Walk 27 ⟨0,0,y,p,a,d,x,f⟩ 23 ⟨0,0,y+x+1,p,a,d,0,f+x⟩ := by
    have j : jumpAt 27 21 := by decide +kernel
    have l : incAt 21 2 28 := by decide +kernel
    have k : decAt 28 6 22 23 := by decide +kernel
    have m : incAt 22 7 27 := by decide +kernel
    induction x generalizing y f with
    | zero => exact (Walk.jump j _).trans ((Walk.inc l _).trans (Walk.zero k _ rfl))
    | succ x ih =>
      rw [show y+x.succ = y+1+x by omega, show f+x.succ = f+1+x by omega]
      exact (Walk.jump j _).trans ((Walk.inc l _).trans
        ((Walk.dec k _ x rfl).trans ((Walk.inc m _).trans (ih _ _))))
  have spread (x u v z : Nat) :
      Walk 23 ⟨0,0,h+1,u,v,z,0,x⟩ 31 (clean 0 (h+1) (u+x) (v+x) (z+x) 0) := by
    have k : decAt 23 7 30 31 := by decide +kernel
    have l : incAt 30 3 24 := by decide +kernel
    have m : incAt 24 5 29 := by decide +kernel
    have n : incAt 29 4 23 := by decide +kernel
    induction x generalizing u v z with
    | zero => exact Walk.zero k _ rfl
    | succ x ih =>
      rw [show u+x.succ = u+1+x by omega, show v+x.succ = v+1+x by omega,
        show z+x.succ = z+1+x by omega]
      exact (Walk.dec k _ x rfl).trans ((Walk.inc l _).trans
        ((Walk.inc m _).trans ((Walk.inc n _).trans (ih _ _ _))))
  have mid := fill h 0 0
  rw [Nat.zero_add] at mid
  exact (clear t).returns (mid.returns ((spread h p a d).returns (by
    have read := read_block (i := 31) (r := 4) (by decide +kernel)
      (fun x y z v => ⟨0,z,h+1,x,v,d+h,0,y⟩)
      (by intro; constructor <;> intros <;> rfl) (by intros; rfl) (by intros; rfl) (p+h) (a+h)
    refine read.returns ?_
    obtain ⟨b,hb⟩ : ∃ b, a+h+(unpair (p+h)).1 = b+1+1 := ⟨a+h+(unpair (p+h)).1-2,by omega⟩
    rw [hb]
    have first : decAt 41 4 42 2305 := by decide +kernel
    have second : decAt 42 4 43 2249 := by decide +kernel
    exact (Walk.dec first _ (b+1) rfl).returns ((Walk.dec second _ b rfl).returns
      (axioms 0 (h+1) _ b _ 0 (.base) .zero (fun _ => ⟨by omega,rfl⟩))))))

/-- The two consuming instructions remove one entry. An axiom reads four
fields and leaves at least one more entry than it started with. -/
def Next (n p m q : Nat) : Prop :=
  (n = m+1 ∧ (unpair p).1 < 2 ∧ q ≤ tail p) ∨
  (n < m ∧ 2 ≤ (unpair p).1 ∧ q = dropFour p)

theorem dispatch {k n : Nat} (w t p d h : Nat) (sw : Stack I k (n+1) (w+1)) (vt : Valid I t) (vh : Valid I h) :
    Returns I k (Next (n+1) p) 25 (clean w t p 0 d h) := by
  have inc : incAt 25 0 23 := by decide +kernel
  have test : decAt 23 7 30 31 := by decide +kernel
  have read := read_block (i := 31) (r := 4) (by decide +kernel)
    (fun x y z v => ⟨w+1,z,t,x,v,d,h,y⟩)
    (by intro; constructor <;> intros <;> rfl) (by intros; rfl) (by intros; rfl) p 0
  refine (Walk.inc inc _).returns ((Walk.zero test _ rfl).returns (read.returns ?_))
  have first : decAt 41 4 42 2305 := by decide +kernel
  have second : decAt 42 4 43 2249 := by decide +kernel
  rw [Nat.zero_add]
  cases e : (unpair p).1 with
  | zero => exact (Walk.zero first _ rfl).returns (shift _ _ _ _ _ sw vt vh (.inl ⟨rfl,by omega,le_rfl⟩))
  | succ b =>
    refine (Walk.dec first _ b rfl).returns ?_
    cases b with
    | zero =>
      exact (Walk.zero second _ rfl).returns
        (apply_rule _ _ _ _ _ sw (fun _ eq => Valid.mp (eq ▸ vh) vt)
          (.inl ⟨rfl,by omega,unpair_right_le _⟩))
    | succ b => exact (Walk.dec second _ b rfl).returns (axioms _ _ _ _ _ _ (.push vt sw) vh
        (fun _ => .inr ⟨by omega,by omega,rfl⟩))

/-- A dispatch always takes at least one step, also on a restart. -/
theorem cycle {k n w t h : Nat} (p d : Nat) (lower : 2 ≤ k) (ready : Ready I k n w t h) :
    ∃ i s, step program (state 20 (clean w t p 0 d h)) = some (state i s) ∧
      Returns I (if n = 0 then k+1 else k)
        (if n = 0 then fun m q => 2 ≤ m ∧ q = dropFour (p+k) else Next n p) i s := by
  have check : decAt 20 0 25 26 := by decide +kernel
  have first : program (label 20) = .decNZ 0 (label 26) (label 25) := check.2.2.2
  rcases ready with ⟨rfl,rfl,rfl⟩ | ⟨sw,vt,vh⟩
  · refine ⟨26, _, ?_, restart t p 0 d _ lower⟩
    simp only [step, state, first]
    rfl
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ sw.positive)
  | succ n =>
    cases w with
    | zero => exact False.elim (sw.ne_zero lower rfl)
    | succ w =>
      refine ⟨25, clean w t p 0 d h, ?_, dispatch w t p d h sw vt vh⟩
      change step program (state 20 (clean (w+1) t p 0 d h)) =
        some (state 25 ((clean (w+1) t p 0 d h).put 0 w))
      unfold step state
      rw [Blocks.Eight.Bank.put_get]
      simp only [first]
      rfl

theorem initial_dispatch : initial = state 20 (clean 0 0 0 0 0 2) := by
  unfold initial state
  congr 1
  funext i
  have : ∀ r : Reg, (if r.val = 6 then 2 else 0) = (clean 0 0 0 0 0 2).get r := by
    simp only [Reg, Fin.forall_fin_succ, Fin.forall_fin_zero]
    repeat' constructor
  exact this i

theorem ready_nonhalting {k n w t h : Nat} (p d : Nat) (lower : 2 ≤ k) (ok : Ready I k n w t h) :
    ¬ PartialRun.Halts (step program) (state 20 (clean w t p 0 d h)) := by
  intro halted
  obtain ⟨n,finish,run,stop⟩ := halted
  suffices safe : ∀ n k j w t p d h, 2 ≤ k → Ready I k j w t h →
      PartialRun.advance (step program) (state 20 (clean w t p 0 d h)) n = some finish → False by
    exact safe n _ _ _ _ _ _ _ lower ok run
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k j w t p d h lower ready trail
    obtain ⟨i,s,first,j',w',t',p',d',h',⟨l,next⟩,ok,_⟩ := cycle p d lower ready
    have one : PartialRun.advance (step program) (state 20 (clean w t p 0 d h)) 1 =
        some (state i s) := by simpa [PartialRun.advance] using first
    obtain ⟨bound,rest⟩ := PartialRun.remaining_of_halted_run (PartialRun.advance_join one next) trail stop
    exact ih (m-(1+l)) (by omega) _ _ _ _ _ _ _ (by split <;> omega) ok rest

theorem register_nonhalting : ¬ PartialRun.Halts (step program) initial := by
  rw [initial_dispatch]
  exact ready_nonhalting (I := ordinary) (n := 0) 0 0 le_rfl (.inl ⟨rfl,rfl,rfl⟩)

theorem nonhalting : ¬ machine.Halts := fun h => register_nonhalting (halts_iff_register.mp h)

end ZF155
