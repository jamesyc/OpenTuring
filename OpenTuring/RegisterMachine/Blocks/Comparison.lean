module
public import OpenTuring.RegisterMachine.Blocks.Views

@[expose] public section
namespace OpenTuring.RegisterMachine.Blocks.Eight
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ArithmeticModel OpenTuring.Internal
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {N : Nat} [NeZero N] {program : Program Reg (Fin N)}
variable (E : Execution program V)
noncomputable section

open scoped Classical
set_option maxHeartbeats 1200000 in
/-- Compare two registers, clearing both and leaving the rest of the bank alone. -/
theorem Comparison.runOn (c : Comparison) {left right : Reg}
    (ok : c.checked program left right) (frame : V → V → Bank V)
    (getH : ∀ h x, (frame h x).get left = h)
    (getX : ∀ h x, (frame h x).get right = x)
    (putH : ∀ h x z, (frame h x).put left z = frame z x)
    (putX : ∀ h x z, (frame h x).put right z = frame h z) (h x : V) :
    E.run c.entry (frame h x) (if h = x then c.equal else c.unequal) (frame 0 0) := by
  obtain ⟨first, testH, positiveH, zeroH, failed, drainX, drainH, checkH⟩ := ok
  have clearH (h : V) : E.run c.drainH (frame h 0) c.unequal (frame 0 0) := by
    induction h using E.induction with
    | defined => rename_i df; apply df <;> apply view₂ putH putX <;> definability
    | zero => exact (E.zero drainH _ (getH ..)).trans (E.zero checkH _ (getH ..))
    | succ h ih => refine (E.dec drainH _ h (getH ..)).trans ?_; rw [putH]; exact ih
  have clearX (h x : V) : E.run c.drainX (frame h x) c.unequal (frame 0 0) := by
    induction x using E.induction with
    | defined => rename_i df; apply df <;> apply view₂ putH putX <;> definability
    | zero => exact (E.zero drainX _ (getX ..)).trans (clearH h)
    | succ x ih => refine (E.dec drainX _ x (getX ..)).trans ?_; rw [putX]; exact ih
  have onFail (h x : V) := (E.jump failed (frame h x)).trans (clearX h x)
  refine (E.jump first _).trans ?_
  induction h using E.induction generalizing x with
  | defined =>
    rename_i defined
    apply Language.Definable.all
    have split (u v : V) :
        E.run c.testH (frame u v) (if u = v then c.equal else c.unequal) (frame 0 0) ↔
        (u = v ∧ E.run c.testH (frame u v) c.equal (frame 0 0)) ∨
        (u ≠ v ∧ E.run c.testH (frame u v) c.unequal (frame 0 0)) := by
      by_cases h : u = v <;> simp [h]
    change Language.Definable ℒₒᵣ (fun v : Fin 2 → V =>
      E.run c.testH (frame (v 1) (v 0)) (if v 1 = v 0 then c.equal else c.unequal) (frame 0 0))
    simp only [split]
    apply Language.Definable.or <;> apply Language.Definable.and
    · definability
    · apply defined <;> apply view₂ putH putX <;> definability
    · definability
    · apply defined <;> apply view₂ putH putX <;> definability
  | zero =>
    refine (E.zero testH _ (getH ..)).trans ?_
    rcases zero_or_succ x with rfl | ⟨x,rfl⟩
    · rw [ite_eq_left rfl]
      exact E.zero zeroH _ (getX ..)
    · rw [ite_eq_right (by simp : (0:V) ≠ x+1)]
      refine (E.dec zeroH _ x (getX ..)).trans ?_
      rw [putX]; exact onFail 0 x
  | succ h ih =>
    refine (E.dec testH _ h (getH ..)).trans ?_
    rw [putH]
    rcases zero_or_succ x with rfl | ⟨x,rfl⟩
    · rw [ite_eq_right (by simp : h+1 ≠ (0:V))]
      exact (E.zero positiveH _ (getX ..)).trans (onFail h 0)
    · simp only [add_left_inj]
      refine (E.dec positiveH _ x (getX ..)).trans ?_
      rw [putX]; exact ih x

/-- The hypothesis and work registers of the eight-register layout. -/
theorem Comparison.run (c : Comparison) (ok : c.checked program 6 7) (w b t p a d h x : V) :
    E.run c.entry ⟨w,b,t,p,a,d,h,x⟩
      (if h = x then c.equal else c.unequal) ⟨w,b,t,p,a,d,0,0⟩ :=
  c.runOn E ok (fun u v => ⟨w,b,t,p,a,d,u,v⟩)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) h x

theorem compare_block {i dead diff : Nat} (code : Compare program i dead diff)
    (w t p a d h f : V) :
    E.run i ⟨w,0,t,p,a,d,h,f⟩ (if h = f then i+8 else diff) (clean w t p a d 0) :=
  (Comparison.contiguous i dead diff).run E code w 0 t p a d h f

end

end OpenTuring.RegisterMachine.Blocks.Eight
