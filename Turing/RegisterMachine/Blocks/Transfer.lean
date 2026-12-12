module
import Mathlib.Tactic.Ring
public import Turing.RegisterMachine.Blocks.Cantor

@[expose] public section
namespace Turing.RegisterMachine.Blocks.Eight
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Turing.ArithmeticModel Turing.Internal
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {N : Nat} [NeZero N] {program : Program Reg (Fin N)}
variable (E : Execution program V)
noncomputable section

private theorem four_zero (x : V) : x+4*0+4 = x+1+1+1+1 := by ring
private theorem four_succ (x b : V) : x+4*(b+1)+4 = x+1+1+1+1+4*b+4 := by ring

theorem move_block {i : Nat} {r s : Reg} (code : MoveBlock program i r s)
    (f : V → V → Bank V)
    (rd : ∀ x y, (f x y).get r = x) (wr : ∀ x y z, (f x y).put r z = f z y)
    (rd' : ∀ x y, (f x y).get s = y) (wr' : ∀ x y z, (f x y).put s z = f x z)
    (x y : V) : E.run i (f x y) (i+2) (f 0 (y+x)) := by
  induction x using E.induction generalizing y with
  | defined =>
    rename_i df
    apply Language.Definable.all
    apply df <;> apply view₂ wr wr' <;> definability
  | zero => simp only [add_zero]; exact E.zero code.1 _ (rd ..)
  | succ x ih =>
    refine (E.dec code.1 _ x (rd ..)).trans ?_
    rw [wr]
    refine (E.inc code.2 _).trans ?_
    rw [rd', wr']
    simpa only [add_assoc, add_comm 1 x] using ih (y+1)

theorem copy_block {i : Nat} {r : Reg} (code : CopyBlock program i r)
    (f : V → V → V → Bank V) (v : Triple f r 2 7) (x t : V) :
    E.run i (f x t 0) (i+5) (f x (t+x) 0) := by
  obtain ⟨a,b,c,d⟩ := code
  have first (x t y : V) : E.run i (f x t y) (i+3) (f 0 (t+x) (y+x)) := by
    induction x using E.induction generalizing t y with
    | defined => defined_triple v
    | zero => simp only [add_zero]; exact E.zero a _ (v.get1 ..)
    | succ x ih =>
      refine (E.dec a _ x (v.get1 ..)).trans ?_
      rw [v.put1]
      refine (E.inc b _).trans ?_
      rw [v.get2, v.put2]
      refine (E.inc c _).trans ?_
      rw [v.get3, v.put3]
      simpa only [add_assoc, add_comm 1 x] using ih (t+1) (y+1)
  refine (first x t 0).trans ?_
  simpa only [zero_add] using move_block E d (fun z u => f u (t+x) z)
    (fun _ _ => v.get3 ..) (fun _ _ _ => v.put3 ..)
    (fun _ _ => v.get1 ..) (fun _ _ _ => v.put1 ..) x 0

theorem push_block {i : Nat} (code : PushBlock program i) (w t p a d h : V) :
    E.run i (clean w t p a d h) (i+8) (clean (cantor t w) 0 p a d h) := by
  have start := move_block E code.1 (fun x y => ⟨x,0,t,p,a,d,h,y⟩)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) w 0
  rw [zero_add] at start
  exact start.trans (pair_block E code.2 (fun x y z => ⟨x,0,y,p,a,d,h,z⟩)
    (by constructor <;> intros <;> rfl) t w)

theorem imp_block {i : Nat} (code : ImpBlock program i) (w t p a d h : V) :
    E.run i (clean w t p a d h) (i+19)
      (clean (cantorRight w) ((4 * cantor t (cantorLeft w) + 4)) p a d h) := by
  obtain ⟨u,v,k,l,m,n,o⟩ := code
  let W := (cantorRight w)
  have scale (b x : V) : E.run (i+14) ⟨W,b,x,p,a,d,h,0⟩ (i+19) (clean W (x+4*b+4) p a d h) := by
    induction b using E.induction generalizing x with
    | defined => rename_i df; apply Language.Definable.all; apply df <;> defined_frame
    | zero =>
      rw [four_zero]
      exact (E.inc k _).trans ((E.inc l _).trans ((E.inc m _).trans
        ((E.inc n _).trans (E.zero o _ rfl))))
    | succ b ih =>
      rw [four_succ]
      exact (E.inc k _).trans ((E.inc l _).trans ((E.inc m _).trans
        ((E.inc n _).trans ((E.dec o _ b rfl).trans (ih (x+1+1+1+1))))))
  refine (unpair_block E u (fun x y z => ⟨x,z,t,p,a,d,h,y⟩)
    (by constructor <;> intros <;> rfl) w).trans ?_
  refine (pair_block E v (fun x y z => ⟨W,x,y,p,a,d,h,z⟩)
    (by constructor <;> intros <;> rfl) t (cantorLeft w)).trans ?_
  simpa only [zero_add, W, add_assoc] using scale (cantor t (cantorLeft w)) 0

theorem read_block {i : Nat} {r : Reg} (code : ReadBlock program i r)
    (f : V → V → V → V → Bank V)
    (v : ∀ u, Triple (fun x y z => f x y z u) 3 7 1)
    (rd' : ∀ x y u, (f x y 0 u).get r = u)
    (wr : ∀ x y u z, (f x y 0 u).put r z = f x y 0 z) (p n : V) :
    E.run i (f p 0 0 n) (i+10) (f (cantorRight p) 0 0 (n+(cantorLeft p))) := by
  refine (unpair_block E code.1 _ (v n) p).trans ?_
  exact move_block E code.2 (fun y u => f (cantorRight p) y 0 u)
    (fun _ u => (v u).get2 ..) (fun _ u _ => (v u).put2 ..)
    (rd' _) (wr _) _ _

end

end Turing.RegisterMachine.Blocks.Eight
