module
public import Turing.RegisterMachine.Blocks.Views

@[expose] public section
namespace Turing.RegisterMachine.Blocks.Eight
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Turing.ArithmeticModel Turing.Internal
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {N : Nat} [NeZero N] {program : Program Reg (Fin N)}
variable (E : Execution program V)
noncomputable section

open scoped Classical
set_option maxHeartbeats 600000 in
theorem compare_block {i dead diff : Nat} (code : Compare program i dead diff)
    (w t p a d h f : V) :
    E.run i ⟨w,0,t,p,a,d,h,f⟩ (if h = f then i+8 else diff) (clean w t p a d 0) := by
  obtain ⟨j,b,c,e,k,l,m,n⟩ := code
  let r (x y : V) : Bank V := ⟨w,0,t,p,a,d,x,y⟩
  have dropH (x : V) : E.run (i+6) (r x 0) diff (r 0 0) := by
    induction x using E.induction with
    | defined => rename_i df; unfold r; apply df <;> defined_frame
    | zero => exact (E.zero m _ rfl).trans (E.zero n _ rfl)
    | succ x ih => exact (E.dec m _ x rfl).trans ih
  have dropF (x y : V) : E.run (i+5) (r x y) diff (r 0 0) := by
    induction y using E.induction with
    | defined => rename_i df; unfold r; apply df <;> defined_frame
    | zero => exact (E.zero l _ rfl).trans (dropH x)
    | succ y ih => exact (E.dec l _ y rfl).trans ih
  refine (E.jump j _).trans ?_
  induction h using E.induction generalizing f with
  | defined =>
    rename_i df
    apply Language.Definable.all
    have choose (x y : V) :
        E.run (i+3) (r x y) (if x = y then i+8 else diff) (r 0 0) ↔
        (x = y ∧ E.run (i+3) (r x y) (i+8) (r 0 0)) ∨
        (x ≠ y ∧ E.run (i+3) (r x y) diff (r 0 0)) := by
      by_cases h : x = y <;> simp [h]
    change Language.Definable ℒₒᵣ (fun v : Fin 2 → V =>
      E.run (i+3) (r (v 1) (v 0)) (if v 1 = v 0 then i+8 else diff) (r 0 0))
    simp only [choose]
    apply Language.Definable.or <;> apply Language.Definable.and
    · definability
    · apply df <;> unfold r <;> defined_frame
    · definability
    · apply df <;> unfold r <;> defined_frame
  | zero =>
    refine (E.zero e _ rfl).trans ?_
    rcases zero_or_succ f with rfl | ⟨f,rfl⟩
    · rw [ite_eq_left rfl]; exact E.zero c _ rfl
    · rw [ite_eq_right (by simp : (0:V) ≠ f+1)]
      exact (E.dec c _ f rfl).trans ((E.jump k _).trans (dropF 0 f))
  | succ h ih =>
    refine (E.dec e _ h rfl).trans ?_
    rcases zero_or_succ f with rfl | ⟨f,rfl⟩
    · rw [ite_eq_right (by simp : h+1 ≠ (0:V))]
      exact (E.zero b _ rfl).trans ((E.jump k _).trans (dropF h 0))
    · simp only [add_left_inj]
      exact (E.dec b _ f rfl).trans (ih f)

end

end Turing.RegisterMachine.Blocks.Eight
