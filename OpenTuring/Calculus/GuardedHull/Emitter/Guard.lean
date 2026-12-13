module
public import OpenTuring.RegisterMachine.Blocks.Transfer
public import OpenTuring.RegisterMachine.Blocks.Comparison
public import OpenTuring.Calculus.GuardedHull

@[expose] public section
namespace OpenTuring.Calculus.GuardedHull.Emitter
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ArithmeticModel OpenTuring.Internal
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open OpenTuring.RegisterMachine OpenTuring.RegisterMachine.Blocks.Eight
open scoped Classical
variable {N : Nat} [NeZero N] {program : Program Reg (Fin N)}
variable (E : Execution program V)
noncomputable section

/-- When a guard fires the two top entries are consumed as implication
antecedents. On a mismatch the stack survives unchanged. -/
theorem guard_block {i dead : Nat}
    (code : MoveBlock program i 2 7 ∧ Compare program (i+2) dead (i+48) ∧ ImpBlock program (i+10) ∧ ImpBlock program (i+29))
    (w u v t p a d h : V) :
    E.run i (clean (cantor u (cantor v w)) t p a d h) (i+48)
      (if h = t then clean w (cI v (cI u 0)) p a d 0
       else clean (cantor u (cantor v w)) 0 p a d 0) := by
  let z := cantor u (cantor v w)
  have move := move_block E code.1 (fun x y => ⟨z,0,x,p,a,d,h,y⟩)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) t 0
  rw [zero_add] at move
  refine move.trans ((compare_block E code.2.1 z 0 p a d h t).trans ?_)
  split
  · have one := imp_block E code.2.2.1 (cantor u (cantor v w)) 0 p a d 0
    have two := imp_block E code.2.2.2 (cantor v w) (cI u 0) p a d 0
    simp only [cantorLeft_pair, cantorRight_pair] at one two
    exact one.trans two
  · exact E.refl _ _

end

end OpenTuring.Calculus.GuardedHull.Emitter
